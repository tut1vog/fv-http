(** * SD-2.0-X, SD2-F51: the source by the making of the response

    An execution of [HXOrder.ORun] says for which request each response
    was made, and lets the server write in any order that its rule
    allows.  [TRHistOrder.Sourced] and [TRHistOrder.deeds_s] take the
    source from that and nothing from the order of writing.  Here:

    - [Plain_]: what is asked of the rules.  A request, a response and
      what is taken for a request are not empty, and a header section is
      read where there is input.  The rules may differ from HF's in all
      else, on both ends, and so may the order of the responses;
    - [order_shape]: every such execution has [TRShape.Shape];
    - [sourced_exact]: the core holds of [Sourced] exactly if there is no
      desync in [deeds_s], in every order.  [sourced_std]: with HF's
      rules, nothing else is asked;
    - [oexec_exact]: the same of an execution kept whole ([HXOrder.oexec]);
    - [Telling]: what more is asked of the reading for the place and the
      making to be compared; [telling_std]: HF's reading has it;
    - [early_place]: a response given before the content of its request
      is about the place where the server was then, and if the request
      is taken later, it is taken from that place.  So the source is the
      same before and after;
    - [in_order_same], [in_order_deeds]: with the order of HF the source
      by the making and the one by the place are the same, fact by fact.
      So what was proved of [TRHop.Wire] stands, and only out of that
      order do the two differ ([TRHistOrder.place_blind]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops QARead QAKeep QARecv QABound TREnds TRLine TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRPledge TRShape HXWrite HXReply HXPledge HXOrder TRHistOrder.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One connection, under rules of any kind *)
Lemma gstep_reads g c d b e b' : GStep g c d b e b' -> asks e = true -> Reads (R_read g) e (snd b).
Proof.
  intros S A. assert (Ru : ruled e = false) by (destruct e; try discriminate A; reflexivity). apply (gstep_other _ _ _ _ _ _ Ru) in S.
  destruct e; try discriminate A; destruct S as ((O & _) & _); unfold SAsks in O; cbn [asks] in O; exact (proj2 O).
Qed.
Record Kept (t : list xev) (b : cconn * sconn) : Prop := {
  kt_len : len (bk_back (book_of t)) = len (s_out (snd b)) + len (s_left (snd b));
  kt_in : bk_in (book_of t) = len (s_all (snd b)); kt_pos : bk_pos (book_of t) = spos (snd b); kt_le : len (s_in (snd b)) <= len (s_all (snd b));
  kt_got : forall a n f, In (a, n, f) (bk_got (book_of t)) -> in_reach (book_of t) (a, n) /\ (f = true -> 0 < n);
  kt_at : bk_at (book_of t) = true -> exists l, bk_got (book_of t) = l ++ [(bk_pos (book_of t), 0, false)] }.
Section Any.
Variables (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation Run := (GRun g c d).
Hypothesis So : Solid (R_read g).
Theorem grun_kept t b : Run t b -> Kept t b.
Proof.
  induction 1 as [|t b e b' R [L0 L1 L2 L3 L4 L6] S]; [constructor; first [reflexivity|apply Nat.le_refl|discriminate|intros * []]|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). pose proof (gstep_reads _ _ _ _ _ _ S) as Rd. destruct b as [k v]. cbn [xapply fst snd] in *.
  destruct (book_of t) as [i p gt en w bk] eqn:Bt. cbn [bk_in bk_pos bk_got bk_at bk_back] in *. unfold in_reach in *. cbn [bk_in fst snd] in *.
  assert (Plain : enter (Bk i p gt en w bk) e = Bk i p gt en w bk -> len (s_out (sapply e v)) + len (s_left (sapply e v)) = len (s_out v) + len (s_left v) -> s_all (sapply e v) = s_all v -> s_in (sapply e v) = s_in v -> Kept (t ++ [e]) (kapply e k, sapply e v)).
  { intros E E1 E2 E3. constructor; rewrite ?book_snoc, ?Bt, ?E; cbn [snd bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; rewrite ?E1, ?E2, ?E3; auto. }
  assert (Said : forall o gs, enter (Bk i p gt en w bk) e = Bk i p gt en w (bk ++ told_ (Bk i p gt en w bk) o gs) -> s_left v = [] -> s_out (sapply e v) = s_out v -> s_left (sapply e v) = text_of gs -> s_all (sapply e v) = s_all v -> s_in (sapply e v) = s_in v -> Kept (t ++ [e]) (kapply e k, sapply e v)).
  { intros o gs E Lf E0 E1 E2 E3. constructor; rewrite ?book_snoc, ?Bt, ?E; cbn [snd bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; rewrite ?E0, ?E1, ?E2, ?E3; auto. rewrite length_app, L0, Lf, told_len. cbn. lia. }
  destruct e as [y|e|j q y a|y|j r0 a z fin m|j st a z fin m|a z| | |y|e|j x a z m due|j q|j q|a z m|j gs cl|j gs|x cl|y| |]; try (apply Plain; reflexivity).
  - (* octets come in *)
    constructor; rewrite ?book_snoc, ?Bt; cbn [snd xapply enter sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; rewrite ?length_app; try assumption; try lia.
    intros a n f I. destruct (L4 _ _ _ I). split; [lia|assumption].
  - (* taken *)
    cbn in Fa. destruct Fa as (_ & Ea & Le). rewrite <- L2 in Ea. subst a.
    assert (Tk : took x = true -> p < z). { intros T. destruct x as [q0|?|?]; try discriminate T. destruct (Rd eq_refl) as (_ & X). apply (so_take _ So) in X. cbn [view v_in] in X. rewrite length_skipn in X. lia. }
    assert (Go : forall g' en' w', enter (Bk i p gt en w bk) (XsTake j x p z m due) = Bk i z g' en' w' bk -> (forall a n f, In (a, n, f) g' -> In (a, n, f) gt \/ a + Nat.max 1 n <= i /\ (f = true -> 0 < n)) -> (w' = true -> exists l, g' = l ++ [(z, 0, false)]) -> Kept (t ++ [XsTake j x p z m due]) (k, sapply (XsTake j x p z m due) v)).
    { intros g' en' w' E H1 H2. constructor; rewrite ?book_snoc, ?Bt, ?E; cbn [snd sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; rewrite ?length_skipn; auto; try lia. intros a n f I. destruct (H1 _ _ _ I) as [J|J]; [exact (L4 _ _ _ J)|exact J]. }
    cbn [kapply]. destruct w.
    + destruct (L6 eq_refl) as (l & El). apply (Go (removelast gt ++ [(p, z - p, took x)]) (en ++ [Some (len gt - 1)]) false); [reflexivity| |discriminate]. intros a n f I. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [left; now apply removelast_in|right]. split; [|intros T; specialize (Tk T); lia].
      assert (p + Nat.max 1 0 <= i) by (apply (L4 p 0 false); rewrite El; apply in_elt). change (Nat.max 1 0) with 1 in *. rewrite L1 in *. lia.
    + destruct (p <? z) eqn:Z.
      * apply (Go (gt ++ [(p, z - p, took x)]) (en ++ [Some (len gt)]) false); [cbn [enter]; now rewrite Z| |discriminate]. intros a n f I. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [now left|right]. apply Nat.ltb_lt in Z. split; [lia|intros _; lia].
      * destruct (refused x && (p <? i)) eqn:W.
        -- apply (Go (gt ++ [(p, 0, false)]) (en ++ [Some (len gt)]) true); [cbn [enter]; now rewrite Z, W| |].
          ++ intros a n f I. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [now left|right]. apply andb_true_iff in W as [_ W]. apply Nat.ltb_lt in W. change (Nat.max 1 0) with 1. split; [lia|discriminate].
          ++ intros _. apply Nat.ltb_ge in Z. exists gt. do 4 f_equal. lia.
        -- apply (Go gt (en ++ [None]) false); [cbn [enter]; now rewrite Z, W|auto|discriminate].
  - (* a header section *)
    pose proof (so_head _ So _ _ (Rd eq_refl)) as T. cbn [view v_in] in T.
    constructor; rewrite ?book_snoc, ?Bt; cbn [snd xapply enter sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; auto; [|eauto].
    intros a n f I. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [exact (L4 _ _ _ I)|]. change (Nat.max 1 0) with 1. split; [|discriminate]. destruct (s_in v); [now destruct T|cbn in *; lia].
  - (* passed over *)
    cbn in Fa. destruct Fa as (Ea & Le & _). rewrite <- L2 in Ea. subst a. constructor; rewrite ?book_snoc, ?Bt; cbn [snd xapply enter sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; rewrite ?length_skipn; auto; try lia.
    intros W. apply andb_true_iff in W as [W1 W2]. destruct (L6 W1) as (l & ->). exists l. apply negb_true_iff, Nat.ltb_ge in W2. do 4 f_equal. lia.
  - cbn in Fa. apply (Said (nth j en None) gs); try reflexivity. apply Fa.
  - cbn in Fa. apply (Said (nth j en None) gs); try reflexivity. apply Fa.
  - cbn in Fa. apply (Said (Some (len gt - 1)) [x]); try reflexivity; [apply Fa|]. cbn. unfold text_of. cbn. now rewrite app_nil_r.
  - cbn in Fa. destruct Fa as (u & Lf). apply Plain; try reflexivity. cbn. rewrite Lf, skipn_app, skipn_all, Nat.sub_diag, !length_app. cbn. lia.
Qed.
Lemma grun_filed t b : Run t b -> Filed t (fst b).
Proof.
  induction 1 as [|t [k s] e b' R (I1 & I2 & I3) S]; [split; [apply Nat.le_refl|split; [intros ? ? ? ? ? []|intros ? ? []]]|]. pose proof (reply_before _ _ _ _ _ R) as (_ & _ & Lk & Lk'). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). cbn [fst snd] in *. apply (f_equal (@len _)) in Lk'. rewrite length_skipn in Lk'.
  assert (Q : files_ (t ++ [e]) = files_ t ++ ev_files e) by (unfold files_; rewrite flat_map_app; cbn; now rewrite app_nil_r). unfold Filed. rewrite Q. change (fst (xapply e (k, s))) with (kapply e k).
  assert (Mo : kpos k <= kpos (kapply e k) /\ c_owner k <= c_owner (kapply e k) /\ len (c_wait (kapply e k)) <= len (c_sent (kapply e k))).
  { unfold kpos, c_owner in *. destruct e; cbn [kapply with_mode c_all c_in c_sent c_wait] in *; rewrite ?length_app, ?length_skipn; cbn [List.length]; try lia; destruct fin; try lia; destruct (c_wait k); cbn [tl List.length] in *; lia. }
  assert (Nw : forall x, In x (ev_files e) -> ev_files e = [x] /\ let '(i, a, z, f, _) := x in a = kpos k /\ i = c_owner k /\ a <= z <= kpos (kapply e k) /\ (f = true -> i < c_owner (kapply e k))).
  { intros x I. destruct e; try contradiction I; destruct I as [<-|[]]; (split; [reflexivity|]); cbn [gfacts fst] in Fa; destruct Fa as ((-> & ->) & Lz & W); (split; [reflexivity|split; [reflexivity|]]); destruct (c_wait k) as [|q os] eqn:Ew; try (now destruct W); unfold kpos, c_owner in *; cbn [kapply c_all c_in c_sent c_wait]; rewrite ?length_skipn, Ew in *; cbn [tl List.length] in *; (split; [lia|intros ->; lia]). }
  split; [apply Mo|]. split.
  - intros i a z f s0 I. apply in_app_or in I as [I|I]; [destruct (I2 _ _ _ _ _ I) as (A & B & C); split; [lia|]; split; [lia|]; intros F; specialize (C F); lia|]. destruct (Nw _ I) as (_ & -> & -> & L & F). split; [lia|]. split; [lia|exact F].
  - intros x y Ix Iy. apply in_app_or in Ix as [Ix|Ix]; apply in_app_or in Iy as [Iy|Iy]; [exact (I3 _ _ Ix Iy)|right|right|left].
    + destruct x as [[[[i a] z] f] s1], y as [[[[i' a'] z'] f'] s2]. destruct (Nw _ Iy) as (_ & -> & -> & _). destruct (I2 _ _ _ _ _ Ix) as (A & B & C). left. repeat split; auto; lia.
    + destruct x as [[[[i a] z] f] s1], y as [[[[i' a'] z'] f'] s2]. destruct (Nw _ Ix) as (_ & -> & -> & _). destruct (I2 _ _ _ _ _ Iy) as (A & B & C). right. repeat split; auto; lia.
    + destruct (Nw _ Ix) as (E & _). rewrite E in Iy. destruct Iy as [<-|[]]. reflexivity.
Qed.
(** Nothing is written once the server has closed. *)
Lemma gstep_write b e b' : GStep g c d b e b' -> s_write (snd b) = WShut \/ s_write (snd b) = WGone -> put ToClient e = [] /\ (s_write (snd b') = WShut \/ s_write (snd b') = WGone).
Proof.
  intros S Sh. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). destruct b as [k s]. cbn [snd xapply] in *. destruct (ruled e) eqn:Ru.
  - unfold GStep in S. rewrite Ru in S. destruct S as (G & _). destruct e; try discriminate Ru; cbn [Gives put sapply s_write] in *; try (split; [reflexivity|exact Sh]); destruct G as (_ & W & _); cbn [fst snd] in W; destruct Sh as [Sh|Sh]; rewrite Sh in W; discriminate W.
  - apply (gstep_other _ _ _ _ _ _ Ru) in S. destruct e; try discriminate Ru; cbn [put sapply s_write] in *; try (split; [reflexivity|]; first [exact Sh|now left|now right]).
    destruct S as ((O & _) & _). cbn in O. destruct O as (_ & [O|[O|O]]); destruct Sh; congruence.
Qed.
Lemma grun_shut t t' b : Run (t ++ t') b -> In XsShut t -> wrote_ (t ++ t') = wrote_ t.
Proof.
  intros R I. assert (Sh : forall t b, Run t b -> In XsShut t -> s_write (snd b) = WShut \/ s_write (snd b) = WGone).
  { clear -g. induction 1 as [|t b e b' R IH S]; [intros []|]. intros I. apply in_app_or in I as [I|[->|[]]]; [exact (proj2 (gstep_write _ _ _ S (IH I)))|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). now left. }
  revert b R. induction t' as [|e t' IH] using rev_ind; intros b R; [now rewrite app_nil_r|]. rewrite app_assoc in *. destruct (reply_last _ _ _ _ _ _ R) as (b0 & R0 & S). rewrite <- (IH _ R0). specialize (Sh _ _ R0 (in_or_app _ _ _ (or_introl I))).
  unfold wrote_, outs. rewrite flat_map_app, length_app. cbn [flat_map]. rewrite app_nil_r, (proj1 (gstep_write _ _ _ S Sh)). cbn. lia.
Qed.
Hypothesis Wr : forall q u, R_write g q u -> u <> [].
Lemma grun_asks t b : Run t b -> Forall (fun y => qi_text y <> []) (begun t).
Proof.
  induction 1 as [|t b e b' _ IH S]; [constructor|]. unfold begun in *. rewrite flat_map_app. apply Forall_app. split; [exact IH|]. cbn [flat_map]. rewrite app_nil_r. destruct e; try constructor; [|constructor].
  destruct S as ((_ & _ & _ & W & _) & _). exact (Wr _ _ W).
Qed.
Lemma begun_mades t : map IReq (begun t) = mades ToServer t.
Proof. unfold mades, begun. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. now rewrite map_app, IH. Qed.
Lemma gens_mades t : map IRsp (gens t) = mades ToClient t.
Proof. unfold mades, gens. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. now rewrite map_app, IH. Qed.
Theorem grun_shape t b : Run t b -> (forall x, In x (gens t) -> ri_text x <> []) -> Shape t.
Proof.
  intros R Nt. destruct (reply_lies _ _ _ ToServer _ _ R) as [Ts Xs]. destruct (reply_lies _ _ _ ToClient _ _ R) as [Tc Xc]. rewrite <- begun_mades in Ts, Xs. rewrite <- gens_mades in Tc, Xc. destruct (reply_octets _ _ _ ToClient _ _ R) as (_ & Oc & Bc). cbn [r_side] in Oc. destruct (grun_filed _ _ R) as (_ & Fk & Fo). constructor.
  - intros i y Y. pose proof (proj1 (Forall_forall _ _) (grun_asks _ _ R) _ (nth_error_In _ _ Y)) as N. cbn in N. destruct (qi_text y); [now destruct N|cbn; lia].
  - intros p i j (y & Y & L) (y' & Y' & L'). assert (E : IReq y = IReq y') by exact (tile_one _ _ _ _ p Ts (in_map IReq _ _ (nth_error_In _ _ Y)) (in_map IReq _ _ (nth_error_In _ _ Y')) L L'). injection E as <-.
    destruct (reply_nums _ _ _ _ _ R) as (_ & Nm & _). pose proof (map_nth_error qi_num _ _ Y) as Q. pose proof (map_nth_error qi_num _ _ Y') as Q'. rewrite Nm, nth_error_seq in Q, Q'. destruct (i <? _); [|discriminate Q]. destruct (j <? _); [|discriminate Q']. cbn [Nat.add] in Q, Q'. congruence.
  - intros t1 t2 a n f -> I. destruct (reply_split _ _ _ _ _ _ R) as (b1 & R1). pose proof (grun_kept _ _ R1) as K. destruct (kt_got _ _ K _ _ _ I) as [Q F]. split; [|exact F]. unfold in_reach in Q. cbn [fst snd] in Q. rewrite (kt_in _ _ K) in Q.
    destruct (reply_lies _ _ _ ToServer _ _ R1) as [T1 X1]. rewrite <- begun_mades in T1, X1. destruct (reply_octets _ _ _ ToServer _ _ R1) as (_ & O1 & (z & B1)). cbn [r_side] in O1.
    destruct (tile_at _ _ a T1) as (m & Im & Om & _); [rewrite X1, B1, <- O1, !length_app; lia|]. apply in_map_iff in Im as (y & <- & Iy). apply In_nth_error in Iy as (i & Y). exists i, y. split; [|exact Om]. rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence). exact Y.
  - exact Nt.
  - exact Tc.
  - rewrite Xc, length_app. unfold wrote_. lia.
  - intros i a z f s I. destruct (Fk _ _ _ _ _ I) as (L & _). split; [apply L|]. destruct (reply_before _ _ _ _ _ R) as (_ & _ & Lk & _). destruct Bc as (z0 & Bc). unfold wrote_. rewrite Bc, length_app, <- Oc. lia.
  - exact Fo.
  - intros t1 t2 -> I. exact (grun_shut _ _ _ R I).
Qed.
End Any.

(** ** Any order (acceptance 3) *)
Record Plain_ (g : rules) : Prop := {
  pn_read : Solid (R_read g);
  pn_write : forall q u, R_write g q u -> u <> [];
  pn_answer : forall v a ps cl, sr_answer (R_reply g) v a ps cl -> Forall (fun p => snd p <> []) ps;
  pn_switch : forall v a ps, sr_switch (R_reply g) v a ps -> Forall (fun p => snd p <> []) ps;
  pn_early : forall v q p cl, sr_early (R_reply g) v q p cl -> snd p <> [] }.
Theorem plain_std c d : Plain_ (ghf c d).
Proof.
  constructor; cbn.
  - exact (solid_std d).
  - intros q u (cl & U). exact (proj1 U).
  - intros v a ps cl (C & _). apply cut_full in C. rewrite Forall_map in C. exact C.
  - intros v a ps (C & _). apply cut_full in C. rewrite Forall_map in C. exact C.
  - intros v q p cl (C & _). apply cut_full in C. inversion C; assumption.
Qed.
Section Order.
Variables (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg).
Local Abbreviation ORun_ := (ORun hd g o c d).
Lemma order_wire t x : ORun_ t x -> GRun (loosen g) c d (wire t) (o_two x).
Proof. intros R. exact (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R))). Qed.
Lemma wire_app t t' : wire (t ++ t') = wire t ++ wire t'.
Proof. unfold wire, plain. now rewrite flat_map_app, strip_app. Qed.
Hypothesis Pl : Plain_ g.
Lemma order_text t x : ORun_ t x -> forall y, In y (gens (wire t)) -> ri_text y <> [].
Proof.
  intros R y I. rewrite <- (made_gens _ _ _ _ _ _ _ R) in I. apply in_map_iff in I as ([y' v] & <- & I). cbn [fst]. revert I. induction R as [|t x e x' _ IH S]; [intros []|]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. intros [I|I]%in_app_or; [exact (IH I)|]. clear IH.
  assert (F : forall gs, Forall (fun p => snd p <> []) (pairs gs) -> In y' gs -> ri_text y' <> []).
  { intros gs H J. unfold pairs in H. rewrite Forall_map, Forall_forall in H. exact (H _ J). }
  destruct S as [e b' A S|a i gs b' T N S|j0 a ps J|j0 a i gs cl s M T P Pq W Lt N C B]; cbn [ev_made] in I.
  - destruct e as [e|x0 cl f|]; [destruct e; destruct I| |destruct I]. destruct I as [I|[]]. injection I as -> _. destruct S as (S & _). destruct S as ((_ & _ & q & _ & E) & _). exact (pn_early _ Pl _ _ _ _ E).
  - apply in_map_iff in I as (z & E & I). injection E as -> _. destruct S as (_ & (_ & _ & a0 & _ & Sw) & _). exact (F _ (pn_switch _ Pl _ _ _ Sw) I).
  - destruct I.
  - apply in_map_iff in I as (z & E & I). injection E as -> _. exact (F _ (pn_answer _ Pl _ _ _ _ C) I).
Qed.
Theorem order_shape t x : ORun_ t x -> Shape (wire t).
Proof. intros R. exact (grun_shape (loosen g) _ _ (pn_read _ Pl) (pn_write _ Pl) _ _ (order_wire _ _ R) (order_text _ _ R)). Qed.
(** Its source, as [TRShape] has it. *)
Definition src_for (t : list oev) (y : rinst) (q : nat) : Prop := (exists j k, Made t y (Some j) /\ nth_error (takes (wire t)) j = Some k /\ q = tk_from k) \/
  exists cl f t1 t2, t = t1 ++ OEv (HEarly y cl f) :: t2 /\ nth_error (takes (wire t)) (ri_group y) = None /\ q = bk_pos (book_of (wire t1)).
Definition src_none (t : list oev) (y : rinst) : Prop := Made t y None.
Lemma early_gens y cl f t1 t2 : In y (gens (wire (t1 ++ OEv (HEarly y cl f) :: t2))).
Proof. change (OEv (HEarly y cl f) :: t2) with ([OEv (HEarly y cl f)] ++ t2). rewrite !wire_app. unfold gens. rewrite !flat_map_app. apply in_or_app. right. now left. Qed.
Lemma sourced_from t x f : ORun_ t x -> (Sourced t f <-> From (src_for t) (src_none t) (wire t) f).
Proof.
  intros R. assert (G : forall y v, Made t y v -> In y (gens (wire t))) by (intros y v M; apply (source_some _ _ _ _ _ _ _ _ R); eauto). split.
  - intros [f0 E W|y j k M N|y M|y cl f0 t1 t2 E N].
    + apply R_wire; [now destruct f0|exact W].
    + apply R_for; [exact (G _ _ M)|left; eauto].
    + apply R_none; [exact (G _ _ M)|exact M].
    + apply R_for; [rewrite E; apply early_gens|right; eauto 8].
  - intros [f0 E W|y q I [(j & k & M & N & ->)|(cl & f0 & t1 & t2 & E & N & ->)]|y I M].
    + apply S_wire; [now destruct f0|exact W].
    + exact (S_for _ _ _ _ M N).
    + exact (S_early _ _ _ _ _ _ E N).
    + exact (S_none _ _ M).
Qed.
Lemma made_from t x e : ORun_ t x -> (deeds_s t e <-> deeds_from (src_for t) (src_none t) (wire t) e).
Proof.
  intros R. assert (G : forall y v, Made t y v -> In y (gens (wire t))) by (intros y v M; apply (source_some _ _ _ _ _ _ _ _ R); eauto). split.
  - intros [e0 E W|y j k M N|y M|y cl f0 t1 t2 E N].
    + apply Q_deed; [now destruct e0|exact W].
    + apply Q_made; [exact (G _ _ M)|left; eauto].
    + apply Q_none; [exact (G _ _ M)|exact M].
    + apply Q_made; [rewrite E; apply early_gens|right; eauto 8].
  - intros [e0 E W|y q I [(j & k & M & N & ->)|(cl & f0 & t1 & t2 & E & N & ->)]|y I M].
    + apply E_wire; [now destruct e0|exact W].
    + exact (E_made _ _ _ _ M N).
    + exact (E_early _ _ _ _ _ _ E N).
    + exact (E_none _ _ M).
Qed.
Lemma core_same {E L} (P P' : @fact E L -> Prop) : (forall f, P f <-> P' f) -> (Core P <-> Core P').
Proof. intros H. split; apply core_less; intros f F; now apply H. Qed.
Lemma desync_same {L} (P P' : deed L -> Prop) : (forall f, P f <-> P' f) -> (Desync P <-> Desync P').
Proof. intros H. split; apply desync_more; intros f F; now apply H. Qed.
Theorem sourced_exact t x : ORun_ t x -> (Core (Sourced t) <-> ~ Desync (deeds_s t)).
Proof.
  intros R. rewrite (core_same _ _ (fun f => sourced_from t x f R)), (desync_same _ _ (fun e => made_from t x e R)). apply shape_exact. exact (order_shape _ _ R).
Qed.
End Order.
Corollary sourced_std hd o c d t x : ORun hd (ghf c d) o c d t x -> (Core (Sourced t) <-> ~ Desync (deeds_s t)).
Proof. exact (sourced_exact _ _ _ _ _ (plain_std c d) t x). Qed.
Corollary oexec_exact E x : Plain_ (y_rules E) -> ORuns E x -> (Core (Sourced (y_events E)) <-> ~ Desync (deeds_s (y_events E))).
Proof. intros P. exact (sourced_exact _ _ _ _ _ P _ x). Qed.

(** ** With the ends that the server is bound to *)
(** [TRPledge.Pledged] in executions of [GRun].  [Sourced_] and [deeds_o]
    are the facts and the deeds of a connection in full: the source by the
    making, and the pledges.  The pledges are of the server's reading; the
    rule for its answers is the one of [loosen], which allows any. *)
Record Pledged_g (g : rules) (c : ccfg) (d : scfg) (t : list xev) (a n : nat) : Prop := {
  pg_in : bk_at (book_of t) = true /\ bk_pos (book_of t) = a;
  pg_can : exists t' b', GRun g c d (t ++ t') b' /\ Took_whole (t ++ t') a n;
  pg_only : forall c0 t0 t' b' n', Same_server t t0 -> GRun g c0 d (t0 ++ t') b' -> Took_whole (t0 ++ t') a n' -> n' = n }.
Definition Bound_g (g : rules) (c : ccfg) (d : scfg) (t : list xev) (a n : nat) : Prop := exists t1 t2, t = t1 ++ t2 /\ Pledged_g g c d t1 a n.
Definition with_bound (Pr : nat -> nat -> Prop) (t : list oev) (f : @fact nat bool) : Prop := Sourced t f \/ exists a n, Pr a n /\ f = Says (bind_ a n).
Definition deeds_with (Pr : nat -> nat -> Prop) (t : list oev) (e : deed bool) : Prop := deeds_s t e \/ exists a n, Pr a n /\ e = Got true a (a + n) true.
Lemma pledged_over g c d t b a n : Solid (R_read g) -> Shape t -> GRun g c d t b -> Bound_g g c d t a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Proof.
  intros So Sh R (t1 & t2 & E & [[At <-] (t' & b' & R' & I) _]). split; [exact (proj2 (kt_got _ _ (grun_kept _ _ _ So _ _ R') _ _ _ I) eq_refl)|].
  rewrite E in R. destruct (reply_split _ _ _ _ _ _ R) as (b1 & R1). destruct (kt_at _ _ (grun_kept _ _ _ So _ _ R1) At) as (l & El).
  destruct (h_got _ Sh t1 t2 (bk_pos (book_of t1)) 0 false E ltac:(rewrite El; apply in_elt)) as ((i & y & Y & L) & _). exists i, y. auto.
Qed.
Section Whole.
Variables (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg).
Hypothesis Pl : Plain_ g.
Local Abbreviation ORun_ := (ORun hd g o c d).
Definition Sourced_ (t : list oev) : @fact nat bool -> Prop := with_bound (Bound_g (loosen g) c d (wire t)) t.
Definition deeds_o (t : list oev) : deed bool -> Prop := deeds_with (Bound_g (loosen g) c d (wire t)) t.
(** Whatever ends are said to bind it, if each is within a request. *)
Theorem with_exact Pr t x : ORun_ t x -> (forall a n, Pr a n -> 0 < n /\ exists i y, nth_error (begun (wire t)) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y)) ->
  (Core (with_bound Pr t) <-> ~ Desync (deeds_with Pr t)).
Proof.
  intros R Ov. pose proof (order_shape _ _ _ _ _ Pl _ _ R) as Sh.
  rewrite (core_same (with_bound Pr t) (From_ (src_for t) (src_none t) (wire t) Pr)), (desync_same (deeds_with Pr t) (deeds_bound (src_for t) (src_none t) (wire t) Pr)); [exact (bound_exact _ _ _ _ Sh Ov)| |].
  - intros e. unfold deeds_with, deeds_bound. now rewrite (made_from _ _ _ _ _ _ _ _ R).
  - intros f. unfold with_bound, From_. now rewrite (sourced_from _ _ _ _ _ _ _ _ R).
Qed.
Theorem formal_exact t x : ORun_ t x -> (Core (Sourced_ t) <-> ~ Desync (deeds_o t)).
Proof.
  intros R. apply (with_exact (Bound_g (loosen g) c d (wire t)) _ _ R). intros a n B. exact (pledged_over (loosen g) _ _ _ _ _ _ (pn_read _ Pl) (order_shape _ _ _ _ _ Pl _ _ R) (order_wire _ _ _ _ _ _ _ R) B).
Qed.
Lemma formal_less t : Core (Sourced_ t) -> Core (Sourced t).
Proof. apply core_less. intros f H. now left. Qed.
End Whole.

(** ** By the making and by the place (acceptance 2) *)
(** [te_idle]: an entry about no request takes nothing.  [te_refuse]: one
    is refused only where there is something.  [te_halt]: a server that
    reads no more goes on with that. *)
Record Telling (r : rule) : Prop := {
  te_solid : Solid r;
  te_idle : forall v a m due z, r_take r v (Idled a) m due z -> v_mode v = Reading /\ len z = len (v_in v);
  te_refuse : forall v st a m due z, r_take r v (Refused st a) m due z -> v_in v <> [] /\ (len z < len (v_in v) \/ m <> Reading);
  te_pass : forall v m z, r_pass r v m z -> len z < len (v_in v) \/ m <> Reading;
  te_halt : forall v, v_mode v = Halted -> (forall a m due z, ~ r_take r v a m due z) /\ forall m z, r_pass r v m z -> m = Halted }.
Theorem telling_std d : Telling (std d).
Proof.
  constructor; cbn.
  - apply solid_std.
  - intros v a m due z (R & _). inversion R; subst. auto.
  - intros v st a m due z (R & _). inversion R as [| |st0 a0 m0 z0 r0 Rf D E1 E2 E3 E4 E5| | | | | ]; subst. split.
    + destruct Rf as (u & y & e & E & B & _). apply proj1 in B. rewrite E. destruct u; [now destruct B|discriminate].
    + destruct D as [(-> & [ -> | -> ])|(P & ->)]; [right; discriminate|right; discriminate|left]. destruct (passed_by_cut _ _ _ P) as (u & -> & N & _). destruct u; [now destruct N|]. rewrite length_app. cbn. lia.
  - intros v m z [(_ & P & ->)|(_ & _ & ->)]; [left|right; discriminate]. destruct (passed_by_cut _ _ _ P) as (u & -> & N & _). destruct u; [now destruct N|]. rewrite length_app. cbn. lia.
  - intros v M. split; [intros a m due z; exact (std_stops d v a m due z (or_intror M))|]. intros m z [(M' & _)|(_ & _ & E)]; [congruence|exact E].
Qed.
Section Tell.
Variables (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation Run := (GRun g c d).
Hypothesis Te : Telling (R_read g).
Lemma takes_snoc t e : takes (t ++ [e]) = takes t ++ ev_takes e.
Proof. unfold takes. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Record Ledger (t : list xev) (b : cconn * sconn) : Prop := {
  lg_len : len (bk_ent (book_of t)) = len (takes t);
  lg_ent : forall j k, nth_error (takes t) j = Some k -> exists o, nth_error (bk_ent (book_of t)) j = Some o /\
    if asked (tk_entry k) then exists i n f, o = Some i /\ nth_error (bk_got (book_of t)) i = Some (tk_from k, n, f) else o = None;
  lg_at : bk_at (book_of t) = true -> s_mode (snd b) <> Reading;
  lg_in : forall q, s_mode (snd b) = Bodying q -> bk_at (book_of t) = true }.
Theorem grun_ledger t b : Run t b -> Ledger t b.
Proof.
  induction 1 as [|t b e b' R [G1 G2 G3 G4] S]; [constructor; cbn; [reflexivity|intros [|j] k E; discriminate E|discriminate|discriminate]|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). pose proof (gstep_reads _ _ _ _ _ _ S) as Rd. pose proof (grun_kept _ _ _ (te_solid _ Te) _ _ R) as K. destruct b as [k v]. cbn [xapply fst snd] in *.
  assert (Lk : len (bk_ent (book_of (t ++ [e]))) = len (takes (t ++ [e]))).
  { rewrite takes_snoc, book_snoc, length_app, <- G1. destruct (book_of t) as [i p gt en w bk]. destruct e; cbn [enter ev_takes bk_ent len]; try lia. destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_ent]; rewrite length_app; reflexivity. }
  assert (Old : ev_takes e = [] -> (exists l, bk_got (book_of (t ++ [e])) = bk_got (book_of t) ++ l) -> bk_ent (book_of (t ++ [e])) = bk_ent (book_of t) -> forall j k0, nth_error (takes (t ++ [e])) j = Some k0 -> exists o, nth_error (bk_ent (book_of (t ++ [e]))) j = Some o /\
    if asked (tk_entry k0) then exists i n f, o = Some i /\ nth_error (bk_got (book_of (t ++ [e]))) i = Some (tk_from k0, n, f) else o = None).
  { intros E (l & El) Ee j k0 N. rewrite takes_snoc, E, app_nil_r in N. destruct (G2 _ _ N) as (o & No & X). exists o. rewrite Ee. split; [exact No|]. destruct (asked (tk_entry k0)); [|exact X]. destruct X as (i & n & f & -> & Ng). exists i, n, f. split; [reflexivity|]. rewrite El, nth_error_app1; [exact Ng|]. apply nth_error_Some. congruence. }
  assert (Same : ev_takes e = [] -> bk_got (book_of (t ++ [e])) = bk_got (book_of t) -> bk_ent (book_of (t ++ [e])) = bk_ent (book_of t) -> bk_at (book_of (t ++ [e])) = bk_at (book_of t) -> s_mode (sapply e v) = s_mode v \/ s_mode (sapply e v) = Halted -> Ledger (t ++ [e]) (kapply e k, sapply e v)).
  { intros E El Ee Ea M. constructor; cbn [snd]; [exact Lk|apply Old; [exact E|exists []; now rewrite app_nil_r|exact Ee]| |].
    - rewrite Ea. intros A. destruct M as [->| ->]; [exact (G3 A)|discriminate].
    - rewrite Ea. intros q. destruct M as [->| ->]; [apply G4|discriminate]. }
  pose proof (kt_pos _ _ K) as Ps. pose proof (kt_in _ _ K) as Pi. pose proof (kt_le _ _ K) as Pl. pose proof (kt_at _ _ K) as Pa. cbn [snd] in Ps, Pi, Pl.
  destruct e as [y|e|j q y a|y|j r0 a z fin m|j st a z fin m|a z| | |y|e|j x a z m due|j q|j q|a z m|j gs cl|j gs|x cl|y| |];
    try (apply Same; first [reflexivity|rewrite book_snoc; destruct (book_of t); reflexivity|cbn [sapply s_mode]; first [now left|now right|destruct cl; auto]]; fail).
  - (* taken *)
    clear Same Old. cbn in Fa. destruct Fa as (_ & Ea & Le). rewrite <- Ps in Ea. subst a. destruct (Rd eq_refl) as (Nb & Tk).
    assert (Lz : len (skipn (z - bk_pos (book_of t)) (s_in v)) = len (s_in v) - (z - bk_pos (book_of t))) by apply length_skipn.
    assert (Idle : asked x = false -> s_mode v = Reading /\ z = bk_pos (book_of t)).
    { destruct x as [q0|st0 a0|a0]; try discriminate. intros _. apply (te_idle _ Te) in Tk. cbn [view v_mode v_in] in Tk. split; [apply Tk|]. unfold spos in *. destruct Tk as [_ Tk]. rewrite Lz in Tk. lia. }
    assert (Nr : z = bk_pos (book_of t) -> asked x = true -> refused x = true /\ bk_pos (book_of t) < bk_in (book_of t) /\ m <> Reading).
    { intros -> A. destruct x as [q0|st0 a0|a0]; try discriminate A.
      - apply (so_take _ (te_solid _ Te)) in Tk. cbn [view v_in] in Tk. rewrite Lz in Tk. lia.
      - destruct (te_refuse _ Te _ _ _ _ _ _ Tk) as [N Q]. cbn [view v_in] in N, Q. split; [reflexivity|]. split; [unfold spos in *; destruct (s_in v); [now destruct N|]; cbn [len] in *; lia|]. destruct Q as [Q|Q]; [rewrite Lz in Q; lia|exact Q]. }
    rewrite book_snoc, takes_snoc in Lk. cbn [ev_takes] in Lk. destruct (book_of t) as [i p gt en w bk] eqn:Eb. cbn [bk_in bk_pos bk_got bk_ent bk_at] in *.
    assert (Go : forall g' o w', enter (Bk i p gt en w bk) (XsTake j x p z m due) = Bk i z g' (en ++ [o]) w' bk -> (forall i0 a n f, nth_error gt i0 = Some (a, n, f) -> exists n' f', nth_error g' i0 = Some (a, n', f')) ->
      (if asked x then exists i0 n f, o = Some i0 /\ nth_error g' i0 = Some (p, n, f) else o = None) -> (w' = true -> m <> Reading) -> Ledger (t ++ [XsTake j x p z m due]) (k, sapply (XsTake j x p z m due) v)).
    { intros g' o w' E Hg Ho Hw. rewrite E in Lk. cbn [bk_ent] in Lk. constructor; rewrite ?book_snoc, ?takes_snoc; cbn [snd ev_takes]; rewrite ?Eb, ?E; cbn [bk_ent bk_got bk_at sapply s_mode].
      - exact Lk.
      - intros j0 k0 N. destruct (Nat.lt_ge_cases j0 (len (takes t))) as [L|L].
        + rewrite nth_error_app1 in N by exact L. destruct (G2 _ _ N) as (o0 & No & X). exists o0. rewrite nth_error_app1 by lia. split; [exact No|]. destruct (asked (tk_entry k0)); [|exact X]. destruct X as (i0 & n & f & -> & Ng). destruct (Hg _ _ _ _ Ng) as (n' & f' & Ng'). eauto 6.
        + rewrite nth_error_app2 in N by exact L. rewrite nth_error_app2 by lia. replace (j0 - len en) with (j0 - len (takes t)) by lia. destruct (j0 - len (takes t)) as [|n]; [|destruct n; discriminate N]. injection N as <-. exists o. split; [reflexivity|exact Ho].
      - exact Hw.
      - intros q E0. destruct (Nb q E0). }
    destruct w.
    + destruct (Pa eq_refl) as (l & El). assert (A : asked x = true) by (destruct (asked x); [reflexivity|]; destruct (Idle eq_refl) as [M _]; destruct (G3 eq_refl M)).
      apply (Go (removelast gt ++ [(p, z - p, took x)]) (Some (len gt - 1)) false); [reflexivity| | |discriminate]; rewrite El, removelast_last.
      * intros i0 a n f N. destruct (Nat.lt_ge_cases i0 (len l)) as [L|L]; [rewrite nth_error_app1 in N |- * by exact L; eauto|]. rewrite nth_error_app2 in N |- * by exact L. destruct (i0 - len l) as [|n0]; [|destruct n0; discriminate N]. injection N as <- <- <-. cbn. eauto.
      * rewrite A. exists (len l), (z - p), (took x). rewrite length_app. cbn [len]. split; [f_equal; lia|]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + assert (App : forall y, (forall i0 a n f, nth_error gt i0 = Some (a, n, f) -> exists n' f', nth_error (gt ++ [y]) i0 = Some (a, n', f'))) by (intros y i0 a n f N; rewrite nth_error_app1 by (apply nth_error_Some; congruence); eauto).
      assert (Lst : forall n f, nth_error (gt ++ [(p, n, f)]) (len gt) = Some (p, n, f)) by (intros; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
      destruct (Nat.ltb_spec p z) as [Lt|Ge].
      * apply (Go (gt ++ [(p, z - p, took x)]) (Some (len gt)) false); [cbn [enter]; now rewrite (proj2 (Nat.ltb_lt _ _) Lt)|apply App| |discriminate]. destruct (asked x); [eauto 6|]. destruct (Idle eq_refl). lia.
      * assert (z = p) as -> by lia. destruct (asked x) eqn:A.
        -- destruct (Nr eq_refl eq_refl) as (Rf & Li & Mr). apply (Go (gt ++ [(p, 0, false)]) (Some (len gt)) true); [cbn [enter]; now rewrite Nat.ltb_irrefl, Rf, (proj2 (Nat.ltb_lt _ _) Li)|apply App|eauto 6|auto].
        -- apply (Go gt None false); [|eauto|reflexivity|discriminate]. cbn [enter]. rewrite Nat.ltb_irrefl. destruct x; try discriminate A. reflexivity.
  - (* a header section *)
    cbn in Fa. destruct Fa as (_ & M). constructor; cbn [snd]; [exact Lk|apply Old; [reflexivity|rewrite book_snoc; destruct (book_of t); cbn; eauto|rewrite book_snoc; now destruct (book_of t)]|discriminate|]. intros _ _. rewrite book_snoc. now destruct (book_of t).
  - (* passed over *)
    cbn in Fa. destruct Fa as (Ea & Le & Nb). destruct (Rd eq_refl) as (Nm & P). rewrite <- Ps in Ea. constructor; cbn [snd]; [exact Lk|apply Old; [reflexivity|exists []; rewrite book_snoc, app_nil_r; now destruct (book_of t)|rewrite book_snoc; now destruct (book_of t)]| |].
    + rewrite book_snoc. destruct (book_of t) as [i p gt en w bk]. cbn [bk_in bk_pos enter bk_at sapply s_mode] in *. intros [W1 W2]%andb_true_iff. apply negb_true_iff, Nat.ltb_ge in W2. destruct (te_pass _ Te _ _ _ P) as [Q|Q]; [|exact Q]. cbn [view v_in] in Q. rewrite length_skipn in Q. unfold spos in *. lia.
    + cbn [sapply s_mode]. intros q E0. destruct (Nm q E0).
Qed.
(** What is said of an octet of a response is said when it is given. *)
Lemma back_there t1 e t2 b o gs x : Run (t1 ++ e :: t2) b -> bk_back (book_of (t1 ++ [e])) = bk_back (book_of t1) ++ told_ (book_of t1) o gs -> len (bk_back (book_of t1)) <= ri_at x < len (bk_back (book_of t1)) + len (text_of gs) ->
  nth_error (bk_back (book_of (t1 ++ e :: t2))) (ri_at x) = Some (rest_ (book_of t1) o).
Proof.
  intros _ E L. change (e :: t2) with ([e] ++ t2). rewrite app_assoc. destruct (back_more (t1 ++ [e]) t2) as (z & ->). rewrite E, <- app_assoc, nth_error_app2 by lia. rewrite nth_error_app1 by (rewrite told_len; lia).
  destruct (nth_error (told_ (book_of t1) o gs) (ri_at x - len (bk_back (book_of t1)))) as [y|] eqn:N; [f_equal; exact (told_at _ _ _ _ _ N)|]. apply nth_error_None in N. rewrite told_len in N. lia.
Qed.
Lemma insts_at i o a ws us x : In x (insts i o a ws us) -> ri_text x <> [] -> len ws = len us -> ri_group x = i /\ a <= ri_at x < a + len (concat us).
Proof.
  revert o a us. induction ws as [|w ws IH]; intros o a [|u us] I N L; try destruct I; try discriminate L.
  - subst x. cbn in *. rewrite length_app. destruct u; [now destruct N|cbn; lia].
  - destruct (IH _ _ _ H N ltac:(cbn in L; lia)) as (-> & X). split; [reflexivity|]. cbn [concat]. rewrite length_app. lia.
Qed.
Definition gives_ans (e : xev) (i : nat) (gs : list rinst) : Prop := (exists cl, e = XsAnswer i gs cl) \/ e = XsSwitch i gs.
Theorem answer_place t1 e t2 b i gs x : Run (t1 ++ e :: t2) b -> gives_ans e i gs -> In x gs -> ri_text x <> [] -> ri_group x = i /\ exists k, nth_error (takes (t1 ++ e :: t2)) i = Some k /\
  if asked (tk_entry k) then place_for (t1 ++ e :: t2) x (tk_from k) else place_none (t1 ++ e :: t2) x.
Proof.
  intros R Ga I N. destruct (reply_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). destruct (gstep_facts _ _ _ _ _ _ S) as (_ & Fa). pose proof (grun_kept _ _ _ (te_solid _ Te) _ _ R0) as K. pose proof (grun_ledger _ _ R0) as G.
  assert (F : Placed (snd b0) i gs /\ s_done (snd b0) < len (s_log (snd b0))) by (destruct Ga as [(cl & ->)| ->]; exact Fa). destruct F as ((Lf & Ei & E) & Lt). rewrite Ei in *. clear i Ei.
  assert (Q : ri_group x = s_done (snd b0) /\ len (s_out (snd b0)) <= ri_at x < len (s_out (snd b0)) + len (text_of gs)) by (rewrite E in I; apply (insts_at _ _ _ _ _ _ I N); unfold news; now rewrite !length_map). split; [apply Q|]. pose proof (kt_len _ _ K) as Lb. rewrite Lf in Lb. cbn [len] in Lb.
  destruct (reply_nums _ _ _ _ _ R0) as (_ & _ & Lg & _). rewrite <- Lg, length_map in Lt. destruct (nth_error (takes t1) (s_done (snd b0))) as [k|] eqn:Nk; [|apply nth_error_None in Nk; lia].
  exists k. split; [unfold takes in *; rewrite flat_map_app, nth_error_app1; [exact Nk|apply nth_error_Some; congruence]|]. destruct (lg_ent _ _ G _ _ Nk) as (o & No & X).
  assert (B : nth_error (bk_back (book_of (t1 ++ e :: t2))) (ri_at x) = Some (rest_ (book_of t1) o)).
  { apply (back_there _ _ _ _ _ gs _ R); [|lia]. rewrite <- (nth_error_nth _ _ None No), book_snoc. destruct (book_of t1) as [i p gt en w bk]. destruct Ga as [(cl & ->)| ->]; reflexivity. }
  destruct (asked (tk_entry k)); [|subst o; exact B]. destruct X as (j & n & f & -> & Ng). exists n. rewrite B. cbn [rest_]. now rewrite Ng.
Qed.
(** The request that a response was given to before its content, taken or
    not. *)
Definition Same_req (t : list xev) (b : cconn * sconn) (j a : nat) : Prop := (exists k, nth_error (takes t) j = Some k /\ tk_from k = a) \/
  len (takes t) = j /\ ((exists q, s_mode (snd b) = Bodying q) /\ bk_pos (book_of t) = a \/ s_mode (snd b) = Halted).
Lemma same_req_on t b e b' j a : Run t b -> GStep g c d b e b' -> Same_req t b j a -> Same_req (t ++ [e]) b' j a.
Proof.
  intros R S H. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). pose proof (gstep_reads _ _ _ _ _ _ S) as Rd. pose proof (kt_pos _ _ (grun_kept _ _ _ (te_solid _ Te) _ _ R)) as Ps. destruct b as [k v]. cbn [xapply fst snd] in *. unfold Same_req in *. cbn [snd] in *. rewrite takes_snoc.
  destruct H as [(k0 & N & E)|(L & H)]; [left; exists k0; split; [rewrite nth_error_app1; [exact N|apply nth_error_Some; congruence]|exact E]|].
  assert (Id : ev_takes e = [] -> bk_pos (book_of (t ++ [e])) = bk_pos (book_of t) -> s_mode (sapply e v) = s_mode v \/ s_mode (sapply e v) = Halted -> len (takes t ++ ev_takes e) = j /\ ((exists q, s_mode (sapply e v) = Bodying q) /\ bk_pos (book_of (t ++ [e])) = a \/ s_mode (sapply e v) = Halted)).
  { intros E1 E2 M. rewrite E1, app_nil_r, E2. split; [exact L|]. destruct M as [->| ->]; [exact H|now right]. }
  destruct e as [y|e|i q y a0|y|i r0 a0 z fin m|i st a0 z fin m|a0 z| | |y|e|i x a0 z m due|i q|i q|a0 z m|i gs cl|i gs|x cl|y| |];
    try (right; apply Id; first [reflexivity|rewrite book_snoc; destruct (book_of t); reflexivity|cbn [sapply s_mode]; first [now left|now right|destruct cl; auto]]; fail).
  - left. cbn in Fa. destruct Fa as (_ & Ea & _). destruct (Rd eq_refl) as (_ & Tk). destruct H as [(_ & Pa)|M]; [|destruct (proj1 (te_halt _ Te (view v) M) _ _ _ _ Tk)].
    eexists. split; [rewrite nth_error_app2, <- L, Nat.sub_diag by lia; reflexivity|]. cbn. congruence.
  - exfalso. cbn in Fa. destruct Fa as (_ & M). destruct H as [((q0 & M') & _)|M']; congruence.
  - right. cbn in Fa. destruct Fa as (_ & _ & Nb). destruct H as [((q0 & M') & _)|M']; [destruct (Nb _ M')|]. destruct (Rd eq_refl) as (_ & P). cbn [ev_takes sapply s_mode]. rewrite app_nil_r. split; [exact L|right]. exact (proj2 (te_halt _ Te (view v) M') _ _ P).
Qed.
Lemma same_req_from t1 t2 b b' j a : Run t1 b -> Same_req t1 b j a -> Run (t1 ++ t2) b' -> Same_req (t1 ++ t2) b' j a.
Proof.
  intros R H. revert b'. induction t2 as [|e t2 IH] using rev_ind; intros b' R'; [rewrite app_nil_r in *; rewrite (reply_state _ _ _ _ _ R'), <- (reply_state _ _ _ _ _ R); exact H|].
  rewrite app_assoc in *. destruct (reply_last _ _ _ _ _ _ R') as (b0 & R0 & S). exact (same_req_on _ _ _ _ _ _ R0 S (IH _ R0)).
Qed.
Theorem early_place t1 x cl t2 b : Run (t1 ++ XsEarly x cl :: t2) b -> ri_text x <> [] -> place_for (t1 ++ XsEarly x cl :: t2) x (bk_pos (book_of t1)) /\
  forall k, nth_error (takes (t1 ++ XsEarly x cl :: t2)) (ri_group x) = Some k -> tk_from k = bk_pos (book_of t1).
Proof.
  intros R N. destruct (reply_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). pose proof S as (((Lf & E1 & E2 & _ & At) & _ & q & M & _) & _). pose proof (grun_kept _ _ _ (te_solid _ Te) _ _ R0) as K. pose proof (grun_ledger _ _ R0) as G. split.
  - pose proof (lg_in _ _ G _ M) as A. destruct (kt_at _ _ K A) as (l & El). pose proof (kt_len _ _ K) as Lb. rewrite Lf in Lb. cbn [len] in Lb. exists 0.
    rewrite (back_there t1 (XsEarly x cl) t2 b (Some (len (bk_got (book_of t1)) - 1)) [x] x R).
    + f_equal. cbn [rest_]. rewrite El, length_app. cbn [len]. replace (len l + 1 - 1) with (len l) by lia. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + rewrite book_snoc. now destruct (book_of t1).
    + unfold text_of. cbn. rewrite app_nil_r. destruct (ri_text x); [now destruct N|cbn; lia].
  - assert (R1 : Run (t1 ++ [XsEarly x cl]) b1) by (econstructor; eassumption). change (XsEarly x cl :: t2) with ([XsEarly x cl] ++ t2) in *. rewrite app_assoc in *.
    assert (H : Same_req (t1 ++ [XsEarly x cl]) b1 (ri_group x) (bk_pos (book_of t1))).
    { destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). right. rewrite takes_snoc. cbn [ev_takes]. rewrite app_nil_r. destruct (reply_nums _ _ _ _ _ R0) as (_ & _ & Lg & _). split; [rewrite E1, E2, <- Lg; now rewrite length_map|]. rewrite book_snoc. destruct (book_of t1) as [i0 p0 gt0 en0 w0 bk0]. cbn [snd xapply sapply s_mode enter bk_pos]. destruct cl; [now right|left; eauto]. }
    intros k Nk. destruct (same_req_from _ _ _ _ _ _ R1 H R) as [(k' & Nk' & E)|(L & _)]; [congruence|]. assert (ri_group x < len (takes ((t1 ++ [XsEarly x cl]) ++ t2))) by (apply nth_error_Some; congruence). lia.
Qed.
End Tell.

(** ** What is known of the source stays (acceptance of 2026-12-29) *)
(** [early_same]: the place where a request is being read when a response
    is given early, and the place of its entry once it is taken, are one.
    [source_kept_on]: so a source that is a fact of an execution is one
    of every longer execution.  [source_one]: and it is the only one that
    the response there has.  So an attribution, once settled, does not
    change as the execution goes on. *)
Section Stay.
Variables (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg).
Hypothesis Te : Telling (R_read g).
Hypothesis Pl : Plain_ g.
Local Abbreviation ORun_ := (ORun hd g o c d).
Theorem early_same t1 x cl f t2 y k : ORun_ (t1 ++ OEv (HEarly x cl f) :: t2) y -> nth_error (takes (wire (t1 ++ OEv (HEarly x cl f) :: t2))) (ri_group x) = Some k -> tk_from k = bk_pos (book_of (wire t1)).
Proof.
  intros R N. pose proof (order_text _ _ _ _ _ Pl _ _ R x (early_gens _ _ _ _ _)) as T. pose proof (order_wire _ _ _ _ _ _ _ R) as Rw.
  change (OEv (HEarly x cl f) :: t2) with ([OEv (HEarly x cl f)] ++ t2) in *. rewrite !wire_app in *.
  exact (proj2 (early_place (loosen g) c d Te _ _ _ _ _ Rw T) _ N).
Qed.
Theorem source_kept_on t t' y m q : ORun_ (t ++ t') y -> Sourced t (Answers m q) -> Sourced (t ++ t') (Answers m q).
Proof.
  intros R H. inversion H as [f E W|x j k M N|x M|x cl f t1 t2 E N]; subst; [discriminate E| |].
  - apply (S_for _ _ j); [now apply source_stays|]. rewrite wire_app. unfold takes in *. rewrite flat_map_app, nth_error_app1; [exact N|apply nth_error_Some; congruence].
  - rewrite <- app_assoc in *. cbn [app] in *. destruct (nth_error (takes (wire (t1 ++ OEv (HEarly x cl f) :: t2 ++ t'))) (ri_group x)) as [k|] eqn:N'.
    + rewrite <- (early_same _ _ _ _ _ _ _ R N'). refine (S_for _ _ _ _ _ N'). exists (ri_group x), true. split; [|reflexivity]. rewrite flat_map_app. apply in_or_app. right. now left.
    + exact (S_early _ _ _ _ _ _ eq_refl N').
Qed.
Theorem none_kept_on t t' m : Sourced t (Stray m) -> Sourced (t ++ t') (Stray m).
Proof. intros H. inversion H as [f E W|x j k M N|x M|x cl f t1 t2 E N]; subst; [discriminate E|]. apply S_none. now apply source_stays. Qed.
Lemma src_only t y x q q' : ORun_ t y -> src_for t x q -> src_for t x q' -> q = q'.
Proof.
  intros R. assert (Em : forall cl f t1 t2, t = t1 ++ OEv (HEarly x cl f) :: t2 -> Made t x (Some (ri_group x))) by (intros cl f t1 t2 ->; exists (ri_group x), true; split; [rewrite flat_map_app; apply in_or_app; right; now left|reflexivity]).
  intros [(j & k & M & N & ->)|(cl & f & t1 & t2 & E & N & ->)] [(j' & k' & M' & N' & ->)|(cl' & f' & t1' & t2' & E' & N' & ->)].
  - pose proof (source_once _ _ _ _ _ _ _ _ _ _ R M M') as [= ->]. congruence.
  - pose proof (source_once _ _ _ _ _ _ _ _ _ _ R M (Em _ _ _ _ E')) as [= ->]. congruence.
  - pose proof (source_once _ _ _ _ _ _ _ _ _ _ R M' (Em _ _ _ _ E)) as [= ->]. congruence.
  - assert (P : forall cl f t1 t2, t = t1 ++ OEv (HEarly x cl f) :: t2 -> place_for (wire t) x (bk_pos (book_of (wire t1)))).
    { intros c1 f1 a1 a2 E1. rewrite E1 in R |- *. pose proof (order_text _ _ _ _ _ Pl _ _ R x (early_gens _ _ _ _ _)) as T. pose proof (order_wire _ _ _ _ _ _ _ R) as Rw.
      change (OEv (HEarly x c1 f1) :: a2) with ([OEv (HEarly x c1 f1)] ++ a2) in *. rewrite !wire_app in *. exact (proj1 (early_place (loosen g) c d Te _ _ _ _ _ Rw T)). }
    destruct (P _ _ _ _ E) as (n & A). destruct (P _ _ _ _ E') as (n' & A'). congruence.
Qed.
Theorem source_one t y m q q' : ORun_ t y -> Sourced t (Answers m q) -> Sourced t (Answers m q') -> q = q'.
Proof.
  intros R H H'. pose proof (order_shape _ _ _ _ _ Pl _ _ R) as Sh. apply (sourced_from _ _ _ _ _ _ _ _ R) in H, H'.
  inversion H as [f E W|x a I F|]; subst; [discriminate E|]. inversion H' as [f E W|x' a' I' F' E1|]; subst; [discriminate E|].
  assert (x' = x) as -> by (apply (sh_same _ Sh _ _ (ri_at x) I' I); pose proof (sh_some (src_for t) (src_none t) _ Sh _ I); pose proof (sh_some (src_for t) (src_none t) _ Sh _ I'); lia).
  now rewrite (src_only _ _ _ _ _ R F F').
Qed.
Theorem source_not_none t y m q : ORun_ t y -> Sourced t (Answers m q) -> ~ Sourced t (Stray m).
Proof.
  intros R H H'. pose proof (order_shape _ _ _ _ _ Pl _ _ R) as Sh. pose proof H as H0. apply (sourced_from _ _ _ _ _ _ _ _ R) in H, H'.
  inversion H as [f E W|x a I F|]; subst; [discriminate E|]. inversion H' as [f E W| |x' I' F' E1]; subst; [discriminate E|].
  assert (x' = x) as -> by (apply (sh_same _ Sh _ _ (ri_at x) I' I); pose proof (sh_some (src_for t) (src_none t) _ Sh _ I); pose proof (sh_some (src_for t) (src_none t) _ Sh _ I'); lia).
  destruct F as [(j & k & M & _)|(cl & f & t1 & t2 & -> & _)]; [discriminate (source_once _ _ _ _ _ _ _ _ _ _ R M F')|].
  assert (M : Made (t1 ++ OEv (HEarly x cl f) :: t2) x (Some (ri_group x))) by (exists (ri_group x), true; split; [rewrite flat_map_app; apply in_or_app; right; now left|reflexivity]).
  discriminate (source_once _ _ _ _ _ _ _ _ _ _ R M F').
Qed.
(** So what a longer execution says of a response already attributed is
    what was said before. *)
Corollary source_settled t t' y m q : ORun_ (t ++ t') y -> Sourced t (Answers m q) -> (forall q', Sourced (t ++ t') (Answers m q') <-> q' = q) /\ ~ Sourced (t ++ t') (Stray m).
Proof.
  intros R H. pose proof (source_kept_on _ _ _ _ _ R H) as H'. split; [|exact (source_not_none _ _ _ _ R H')]. intros q'. split; [intros K; exact (source_one _ _ _ _ _ R K H')|now intros ->].
Qed.
End Stay.

(** ** With the order of HF the two are one *)
Section Same.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Hypothesis Te : Telling (R_read g).
Hypothesis Pl : Plain_ g.
Local Abbreviation ORun_ := (ORun hd g in_order c d).
Lemma order_at t1 e t2 y : ORun_ (t1 ++ e :: t2) y -> exists y0 y1, ORun_ t1 y0 /\ OStep hd g in_order c d y0 e y1.
Proof.
  change (e :: t2) with ([e] ++ t2). rewrite app_assoc. intros R. destruct (order_split _ _ _ _ _ _ _ _ R) as (y1 & R1). inversion R1 as [E|t0 y0 e0 y2 R0 S E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto.
Qed.
Lemma wire_mid t1 e t2 : wire (t1 ++ e :: t2) = wire t1 ++ strip (ev_plain e) ++ wire t2.
Proof. change (e :: t2) with ([e] ++ t2). rewrite !wire_app. f_equal. f_equal. unfold wire, plain. cbn. now rewrite app_nil_r. Qed.
(** What was made for a request rests on that request. *)
Theorem made_place t y x : ORun_ t y -> (forall q, src_for t x q -> place_for (wire t) x q) /\ (src_none t x -> place_none (wire t) x).
Proof.
  intros R. pose proof (order_wire _ _ _ _ _ _ _ R) as Rw.
  assert (Tel : Telling (R_read (loosen g))) by exact Te.
  assert (A : forall j b, In (x, (j, b)) (flat_map ev_made t) -> (exists k, nth_error (takes (wire t)) j = Some k /\ b = asked (tk_entry k) /\ if b then place_for (wire t) x (tk_from k) else place_none (wire t) x) \/
    exists t1 cl f t2, t = t1 ++ OEv (HEarly x cl f) :: t2 /\ j = ri_group x /\ b = true).
  { intros j b I. assert (Nx : ri_text x <> []). { apply (order_text _ _ _ _ _ Pl _ _ R). rewrite <- (made_gens _ _ _ _ _ _ _ R). exact (in_map fst _ _ I). }
    pose proof (in_order_turn _ _ _ _ _ _ _ _ R (ex_intro _ b I)) as Ej. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (t1 & t2 & Et).
    assert (Ans : forall a i gs e0, strip (ev_plain e) = [e0] -> gives_ans e0 i gs -> In x gs -> In (x, (j, b)) (map (fun z => (z, (j, asked a))) gs) -> (exists k, nth_error (takes (wire t1)) j = Some k /\ tk_entry k = a) ->
      exists k, nth_error (takes (wire t)) j = Some k /\ b = asked (tk_entry k) /\ if b then place_for (wire t) x (tk_from k) else place_none (wire t) x).
    { intros a i gs e0 E Ga J Jb (k0 & N0 & A0). rewrite Et, wire_mid, E in Rw |- *. cbn [app] in *. destruct (answer_place _ _ _ Tel _ _ _ _ _ _ _ Rw Ga J Nx) as (<- & k & Nk & P). rewrite <- Ej in Nk. exists k. split; [exact Nk|].
      assert (k0 = k) as <-. { unfold takes in N0, Nk. rewrite flat_map_app, nth_error_app1 in Nk by (apply nth_error_Some; congruence). congruence. }
      assert (Eb : b = asked (tk_entry k0)) by (apply in_map_iff in Jb as (z & Q & _); congruence). split; [exact Eb|]. rewrite Eb. exact P. }
    rewrite Et in R. destruct (order_at _ _ _ _ R) as (y0 & y1 & R0 & S). pose proof (order_wire _ _ _ _ _ _ _ R0) as Rw0. destruct (reply_nums _ _ _ _ _ Rw0) as (_ & _ & Lg & _).
    assert (Tk : forall a, nth_error (s_log (snd (o_two y0))) j = Some a -> exists k, nth_error (takes (wire t1)) j = Some k /\ tk_entry k = a).
    { intros a N. rewrite <- Lg, nth_error_map in N. destruct (nth_error (takes (wire t1)) j) as [k|]; [|discriminate N]. injection N as <-. eauto. }
    destruct S as [e b' Ae S|a i gs b' T N S|j0 a ps J|j0 a i gs cl s M T P Pq W Lt N C B]; cbn [ev_made] in I.
    - destruct e as [e|x0 cl f|]; [destruct e; destruct I| |destruct I]. destruct I as [I|[]]. injection I as -> <- <-. right. eauto 9.
    - left. pose proof I as I'. apply in_map_iff in I' as (z & Q & Iz). injection Q as -> -> _. exact (Ans a j gs _ eq_refl (or_intror eq_refl) Iz I (Tk _ N)).
    - destruct I.
    - left. pose proof I as I'. apply in_map_iff in I' as (z & Q & Iz). injection Q as -> -> _. exact (Ans a i gs _ eq_refl (or_introl (ex_intro _ cl eq_refl)) Iz I (Tk _ N)). }
  assert (Er : forall t1 cl f t2, t = t1 ++ OEv (HEarly x cl f) :: t2 -> place_for (wire t) x (bk_pos (book_of (wire t1))) /\ forall k, nth_error (takes (wire t)) (ri_group x) = Some k -> tk_from k = bk_pos (book_of (wire t1))).
  { intros t1 cl f t2 E. assert (Nx : ri_text x <> []) by (apply (order_text _ _ _ _ _ Pl _ _ R); rewrite E; apply early_gens). rewrite E, wire_mid in Rw |- *. cbn [ev_plain strip flat_map app] in *. exact (early_place _ _ _ Tel _ _ _ _ _ Rw Nx). }
  split.
  - intros q [(j & k & (j' & b & I & Eb) & N & ->)|(cl & f & t1 & t2 & E & _ & ->)]; [|exact (proj1 (Er _ _ _ _ E))]. destruct b; [|discriminate Eb]. injection Eb as <-. destruct (A _ _ I) as [(k' & N' & _ & P)|(t1 & cl & f & t2 & E & Ej & _)].
    + rewrite N in N'. injection N' as <-. exact P.
    + destruct (Er _ _ _ _ E) as [P Q]. subst j. rewrite (Q _ N). exact P.
  - intros (j & b & I & Eb). destruct b; [discriminate Eb|]. destruct (A _ _ I) as [(k' & _ & _ & P)|(t1 & cl & f & t2 & _ & _ & X)]; [exact P|discriminate X].
Qed.
(** Every response has the one or the other. *)
Lemma made_or t y x : ORun_ t y -> In x (gens (wire t)) -> (exists q, src_for t x q) \/ src_none t x.
Proof.
  intros R I. apply (source_some _ _ _ _ _ _ _ _ R) in I as ([j|] & M); [left|right; exact M]. pose proof (source_kept _ _ _ _ _ _ _ _ _ R M) as (q & K).
  apply (sourced_from _ _ _ _ _ _ _ _ R) in K. inversion K as [f0 B _ E|r q0 Ir F [E1 E2]|]; [subst f0; discriminate B|]. exists q0. assert (r = x) as <-; [|exact F].
  assert (Ix : In x (gens (wire t))) by (apply (source_some _ _ _ _ _ _ _ _ R); eauto). pose proof (order_text _ _ _ _ _ Pl _ _ R _ Ir) as N1. pose proof (order_text _ _ _ _ _ Pl _ _ R _ Ix) as N2.
  apply (one_place _ _ _ _ _ _ _ _ _ (ri_at x) R Ir Ix); destruct (ri_text r), (ri_text x); try contradiction; cbn; lia.
Qed.
Theorem in_order_same t y f : ORun_ t y -> (Sourced t f <-> Wire (wire t) f).
Proof.
  intros R. rewrite (sourced_from _ _ _ _ _ _ _ _ R), <- (by_place (wire t) f).  split.
  - intros [f0 E W|x q I F|x I M]; [now apply R_wire|apply R_for; [exact I|exact (proj1 (made_place _ _ x R) _ F)]|apply R_none; [exact I|exact (proj2 (made_place _ _ x R) M)]].
  - intros [f0 E W|x q I (n & N)|x I N]; [now apply R_wire| |].
    + destruct (made_or _ _ _ R I) as [(q' & F)|M]; [|pose proof (proj2 (made_place _ _ x R) M) as P; unfold place_none in P; congruence]. destruct (proj1 (made_place _ _ x R) _ F) as (n' & N'). assert (q' = q) as -> by congruence. exact (R_for _ _ _ _ _ I F).
    + destruct (made_or _ _ _ R I) as [(q' & F)|M]; [|exact (R_none _ _ _ _ I M)]. destruct (proj1 (made_place _ _ x R) _ F) as (n' & N'). unfold place_none in N. congruence.
Qed.
Theorem in_order_deeds t y e : ORun_ t y -> (deeds_s t e <-> deeds1 (wire t) e).
Proof.
  intros R. rewrite (made_from _ _ _ _ _ _ _ _ R), <- (by_place_deeds (wire t) e). split.
  - intros [f0 E W|x q I F|x I M]; [now apply Q_deed|apply Q_made; [exact I|exact (proj1 (made_place _ _ x R) _ F)]|apply Q_none; [exact I|exact (proj2 (made_place _ _ x R) M)]].
  - intros [f0 E W|x q I (n & N)|x I N]; [now apply Q_deed| |].
    + destruct (made_or _ _ _ R I) as [(q' & F)|M]; [|pose proof (proj2 (made_place _ _ x R) M) as P; unfold place_none in P; congruence]. destruct (proj1 (made_place _ _ x R) _ F) as (n' & N'). assert (q' = q) as -> by congruence. exact (Q_made _ _ _ _ _ I F).
    + destruct (made_or _ _ _ R I) as [(q' & F)|M]; [|exact (Q_none _ _ _ _ I M)]. destruct (proj1 (made_place _ _ x R) _ F) as (n' & N'). unfold place_none in N. congruence.
Qed.
Corollary in_order_core t y : ORun_ t y -> (Core (Sourced t) <-> Core (Wire (wire t))).
Proof. intros R. exact (core_same _ _ (fun f => in_order_same t y f R)). Qed.
End Same.
Corollary same_std hd c d t y : ORun hd (ghf c d) in_order c d t y -> (forall f, Sourced t f <-> Wire (wire t) f) /\ forall e, deeds_s t e <-> deeds1 (wire t) e.
Proof. intros R. split; [intros f; exact (in_order_same _ (ghf c d) _ _ (telling_std d) (plain_std c d) _ _ f R)|intros e; exact (in_order_deeds _ (ghf c d) _ _ (telling_std d) (plain_std c d) _ _ e R)]. Qed.
(** With the pledges of [TRPledge] too: in executions with the usual order
    the facts and the deeds of before are these. *)
Theorem same_with hd g c d Pr t y : Telling (R_read g) -> Plain_ g -> ORun hd g in_order c d t y ->
  (forall f, with_bound Pr t f <-> Wire (wire t) f \/ exists a n, Pr a n /\ f = Says (bind_ a n)) /\ forall e, deeds_with Pr t e <-> deeds1 (wire t) e \/ exists a n, Pr a n /\ e = Got true a (a + n) true.
Proof. intros Te Pl R. split; intros f; unfold with_bound, deeds_with; [now rewrite (in_order_same _ _ _ _ Te Pl _ _ f R)|now rewrite (in_order_deeds _ _ _ _ Te Pl _ _ f R)]. Qed.
Corollary same_rule hd g c d r cc sc t y : Telling (R_read g) -> Plain_ g -> ORun hd g in_order c d t y ->
  (forall f, with_bound (Bound_in r cc sc (wire t)) t f <-> Wire_ r cc sc (wire t) f) /\ forall e, deeds_with (Bound_in r cc sc (wire t)) t e <-> deeds_ r cc sc (wire t) e.
Proof. exact (same_with hd g c d _ t y). Qed.
