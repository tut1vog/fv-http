(** * FS-S10-B: SD 2.2, candidate for HTTP/1.1: the core and the desync of
      one connection

    A candidate (FS21).  SD 2.0 and SD 2.1 stay as they are.  All that
    differs from them is where a response ends.

    - [Deeds2]: the deeds of SD 2.1 with the end in force
      ([FSEnd.effective], [FSEnd.by_request]);
    - [Bound2] (FS25), in place of [TRHop.Commits]: what a server is bound
      to for a response.  [TRHop.C_more], "and more is to come", is gone:
      it was said of what is not yet written, and could not be taken back.
      What ends itself is whole when it is all written ([B_full]).  Once
      the server has shut, what is written is whole ([B_whole]) or given up
      ([B_cut]), by the method of the request in its place;
    - [breach_exact2], [core_exact2] (FS26): two facts contradict each
      other exactly where there is a desync, and the core holds exactly
      where there is none.  Of any trace with [TRShape.Shape], with any
      source and any ends the server is bound to take;
    - [facts2_more]: no fact is taken back.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRPledge TRShape TRBreach FSEnd.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** What a server is bound to *)
Inductive Bound2 (t : list xev) (g : HFXRun.rinst) : nat -> ext -> Prop :=
| B_sent : ri_at g < wrote_ t -> Bound2 t g (Nat.min (stop g) (wrote_ t)) Part
| B_full : Framed g -> stop g <= wrote_ t -> Bound2 t g (stop g) Whole
| B_close : ~ Framed g -> In XsShut t -> ri_at g < wrote_ t -> Bound2 t g (Nat.min (stop g) (wrote_ t)) Whole
| B_whole : Framed g -> In XsShut t -> ri_at g < wrote_ t < stop g -> Is_whole by_request t g -> Bound2 t g (wrote_ t) Whole
| B_cut : Framed g -> In XsShut t -> ri_at g < wrote_ t < stop g -> Is_cut by_request t g -> Bound2 t g (wrote_ t) Broken.
(** Said of a response, and by nobody who asked: by its server. *)
Definition promise (f : @fact nat bool) : bool := match f with Says c => negb (c_line c) && match c_who c with None => true | _ => false end | _ => false end.
Section Cand.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev) (Pr : nat -> nat -> Prop).
Inductive Facts2 : @fact nat bool -> Prop :=
| N_old f : promise f = false -> From_ For None_ t Pr f -> Facts2 f
| N_give t1 t2 g l s z e : t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Bound2 t1 g z e -> Facts2 (Says (Claim_ None false (ri_at g) z e l)).
Definition Deeds2 : deed bool -> Prop := effective by_request (deeds_bound For None_ t Pr) t.
End Cand.

Lemma judge_same t1 t2 g : wrote_ (t1 ++ t2) = wrote_ t1 -> (Is_whole by_request t1 g -> Is_whole by_request (t1 ++ t2) g) /\ (Is_cut by_request t1 g -> Is_cut by_request (t1 ++ t2) g).
Proof.
  intros W. split; intros (y & Y & V); exists y; (split; [rewrite begun_app; now apply nth_app|]); unfold put_of in *; now rewrite W.
Qed.
Lemma judge_once t g : Is_whole by_request t g -> ~ Is_cut by_request t g.
Proof. intros (y & Y & V) (y' & Y' & V'). rewrite Y in Y'. injection Y' as <-. exact (V' V). Qed.
Lemma bound_low t g z e : ri_at g < stop g -> Bound2 t g z e -> ri_at g < z <= stop g /\ z <= wrote_ t.
Proof. intros L C. destruct C; lia. Qed.

(** ** The core and the desync *)
Section Conn.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev) (Pr : nat -> nat -> Prop).
Hypothesis S : Shape t.
Hypothesis Ov : forall a n, Pr a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Local Abbreviation E := (deeds_bound For None_ t Pr).
Local Abbreviation Facts := (Facts2 For None_ t Pr).
Local Abbreviation Deeds := (Deeds2 For None_ t Pr).
Local Abbreviation some_ := (sh_some For None_ t S).
Lemma old_of d : Deeds d -> put_rsp d = false -> E d.
Proof. exact (back_rest _ _ _ d). Qed.
Lemma wire_in d : deeds1 t d -> by_maker d = false -> put_rsp d = false -> Deeds d.
Proof. intros H B N. apply F_rest; [exact N|]. left. now constructor. Qed.
Lemma made_in d : deeds_from For None_ t d -> put_rsp d = false -> Deeds d.
Proof. intros H N. apply F_rest; [exact N|]. now left. Qed.
Lemma fact_in f : Wire t f -> by_source f = false -> promise f = false -> Facts f.
Proof. intros H B N. apply N_old; [exact N|]. left. now constructor. Qed.
Lemma back_in f : From For None_ t f -> promise f = false -> Facts f.
Proof. intros H N. apply N_old; [exact N|]. now left. Qed.
Lemma facts_say c : Facts (Says c) -> (Wire t (Says c) /\ promise (Says c) = false) \/ (exists a n, Pr a n /\ c = bind_ a n) \/ exists t1 t2 g l s z e, t = t1 ++ t2 /\ In (g, l, s) (gives_ t1) /\ Bound2 t1 g z e /\ c = Claim_ None false (ri_at g) z e l.
Proof. intros H. inversion H as [f N [W|(a & n & B & Q)] E0|t1 t2 g l s z e Q I B E0]; subst; [left; split; [exact (proj1 (from_says _ _ _ _) W)|exact N]|right; left; injection Q as ->; eauto|right; right; do 7 eexists; eauto]. Qed.

(** *** From a breach to a desync *)
(** What the server took, or is bound to take, is a request from its start
    and no more than that, or here is the desync. *)
Lemma cut_or a n f : Deeds (Got true a (a + n) f) -> (f = true -> 0 < n) -> (exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y)) ->
  (exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y))) \/ Desync Deeds.
Proof.
  intros G Pn (i & y & Y & L). pose proof (wire_in _ (H_ask t _ _ Y) eq_refl eq_refl) as P.
  destruct (Nat.eq_dec (qi_at y) a) as [<-|X]; [|right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia].
  destruct (Nat.le_gt_cases n (len (qi_text y))) as [Q|Q]; [|right; left; refine (DM_long _ _ _ _ _ _ P G _); lia].
  destruct f; [|left; exists i, y; repeat split; auto; discriminate]. destruct (Nat.eq_dec n (len (qi_text y))) as [Q'|Q']; [left; exists i, y; auto|right; left; refine (DM_short _ _ _ _ _ _ P G _); lia].
Qed.
Lemma up_or c : Facts (Says c) -> c_line c = true -> Of_begun t c \/ Desync Deeds.
Proof.
  intros [[W _]|[(a & n & B & ->)|(? & ? & ? & ? & ? & ? & ? & _ & _ & _ & ->)]]%facts_say Li; [| |discriminate Li].
  - inversion W as [i y N|t1 t2 a n f E0 I|? ? g l s ? ? ? I ?|i a z f s I| | | |]; subst c; try discriminate Li.
    + left. exists i, y. cbn. repeat split; auto; [intros x [= <-]; reflexivity|discriminate].
    + destruct (h_got _ S _ _ _ _ _ E0 I) as (Q & Pn). destruct (cut_or a n f (wire_in _ (H_take t _ _ _ _ _ E0 I) eq_refl eq_refl) Pn Q) as [(i & y & Y & At & Le & Al)|D]; [|now right].
      left. pose proof (h_ask _ S _ _ Y) as Ps. exists i, y. split; [exact Y|]. cbn [c_from c_to c_last c_who c_ext]. unfold over_. subst a. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [discriminate|].
      split; [|destruct f; discriminate]. destruct f; [|discriminate]. intros _. rewrite (Al eq_refl). lia.
  - destruct (Ov _ _ B) as (Pn & Q). destruct (cut_or a n true ltac:(apply F_rest; [reflexivity|right; eauto]) (fun _ => Pn) Q) as [(i & y & Y & At & Le & Al)|D]; [|now right].
    left. exists i, y. cbn. specialize (Al eq_refl). repeat split; auto; try discriminate; lia.
Qed.
(** One response, and one place where the client had one. *)
Lemma end_or g l s i a z f s' : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z ->
  (ri_at g = a /\ l = f /\ Nat.min (stop g) (wrote_ t) <= z) \/ Desync Deeds.
Proof.
  intros I J M. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. pose proof (F_sent _ _ _ _ _ _ I : Deeds (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_)) as P. pose proof (wire_in _ (H_read t _ _ _ _ _ J ltac:(lia)) eq_refl eq_refl) as G.
  destruct (Nat.lt_trichotomy (ri_at g) a) as [X|[X|X]]; [right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia| |right; left; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia]. subst a.
  destruct (Bool.bool_dec l f) as [<-|X].
  2: { right. right. right. right. exists (false, ri_at g), (fate_of l s), (fate_of f s'). split; [exact (wire_in _ (H_then_s t _ _ _ I) eq_refl eq_refl)|]. split; [exact (wire_in _ (H_then_c t _ _ _ _ _ J ltac:(lia)) eq_refl eq_refl)|]. destruct l, f, s, s'; try discriminate; now destruct X. }
  destruct (Nat.le_gt_cases (Nat.min (stop g) (wrote_ t)) z) as [Lo|X]; [auto|right; left; exact (DM_short _ _ _ _ _ _ P G X)].
Qed.
Lemma framed_or g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z -> Framed g -> stop g <= wrote_ t -> stop g = z \/ Desync Deeds.
Proof.
  intros I J M F Fu. pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg. pose proof (wire_in _ (H_read t _ _ _ _ _ J M) eq_refl eq_refl) as G. pose proof (F_full _ _ _ _ _ _ I F Fu : Deeds (Put false (ri_at g) (stop g) Over)) as P.
  destruct (Nat.lt_trichotomy (stop g) z) as [X|[X|X]]; [right; left; refine (DM_long _ _ _ _ _ _ P G _); lia|now left|right; left; exact (DM_short _ _ _ _ _ _ P G X)].
Qed.
Lemma stop_or g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z -> z <= stop g \/ Desync Deeds.
Proof.
  intros I J M. destruct (Nat.le_gt_cases z (stop g)) as [Q|Q]; [now left|]. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (sh_at For _ S (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg). pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg.
  destruct (end_or _ _ _ _ _ _ _ _ I' J ltac:(lia)) as [(Ea & _)|D]; [exfalso|now right]. assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection X as -> _ _. lia.
Qed.
(** A claim on a response, against what the client had. *)
Lemma file_or g l s i a z f s' t1 t2 z0 e : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> t = t1 ++ t2 -> Bound2 t1 g z0 e -> Nat.max (ri_at g) a < Nat.min z0 z ->
  (ri_at g = a /\ l = f /\ z0 <= z /\ (e = Whole -> z <= z0) /\ e <> Broken) \/ Desync Deeds.
Proof.
  intros I J Et C M. pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg. destruct (bound_low _ _ _ _ Sg C) as [Lz Lz']. pose proof (wrote_more t1 t2) as Mo. rewrite <- Et in Mo. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw].
  destruct (end_or _ _ _ _ _ _ _ _ I J ltac:(lia)) as [(<- & <- & Lo)|D]; [|now right]. assert (Lt0 : ri_at g < z) by lia.
  destruct C as [Lt|Fr Le|Nf Sh Lt|Fr Sh Lt V|Fr Sh Lt V].
  - left. repeat split; auto; first [lia|discriminate|(intros _; lia)].
  - destruct (framed_or _ _ _ _ _ _ _ I J Lt0 Fr ltac:(lia)) as [Q|D]; [|now right]. left. repeat split; auto; first [lia|discriminate|(intros _; lia)].
  - pose proof (h_shut _ S _ _ Et Sh) as W. destruct (stop_or _ _ _ _ _ _ _ I J Lt0) as [Q|D]; [|now right]. left. repeat split; auto; first [lia|discriminate|(intros _; lia)].
  - pose proof (h_shut _ S _ _ Et Sh) as W. left. repeat split; auto; first [lia|discriminate|(intros _; lia)].
  - pose proof (h_shut _ S _ _ Et Sh) as W. right. left. rewrite <- W in Lt. refine (DM_cut _ false (ri_at g) (wrote_ t) z (F_cut _ _ _ _ _ _ I Fr _ Lt _) (wire_in _ (H_read t _ _ _ _ _ J Lt0) eq_refl eq_refl) (proj1 Lt)).
    + rewrite Et. apply in_or_app. now left.
    + rewrite Et in W |- *. exact (proj2 (judge_same _ _ _ W) V).
Qed.
(** What the server says of one response, at two times. *)
Lemma bound_same t1 t2 u1 u2 g z e z' e' : In g (gens t) -> t = t1 ++ t2 -> t = u1 ++ u2 -> Bound2 t1 g z e -> Bound2 u1 g z' e' -> e = Whole -> z' <= z /\ e' <> Broken.
Proof.
  intros Ig E1 E2 C D ->. pose proof (some_ _ Ig) as Sg. destruct (bound_low _ _ _ _ Sg D) as [Lz Lz']. pose proof (wrote_more u1 u2) as Mo. rewrite <- E2 in Mo. pose proof (wrote_more t1 t2) as Mo'. rewrite <- E1 in Mo'.
  inversion C as [|Fr Le|Nf Sh Lt|Fr Sh Lt V|]; subst z; try discriminate.
  - split; [lia|]. inversion D as [| | | |Fr' Sh' Lt' V']; subst z' e'; try discriminate. pose proof (h_shut _ S _ _ E2 Sh'). lia.
  - pose proof (h_shut _ S _ _ E1 Sh) as W. split; [lia|]. inversion D; subst; try discriminate. now destruct Nf.
  - pose proof (h_shut _ S _ _ E1 Sh) as W. split; [lia|]. inversion D as [| | | |Fr' Sh' Lt' V']; subst z' e'; try discriminate. pose proof (h_shut _ S _ _ E2 Sh') as W'. exfalso.
    rewrite E1 in W. rewrite E2 in W'. apply (judge_once t g); [rewrite E1; exact (proj1 (judge_same _ _ _ W) V)|rewrite E2; exact (proj2 (judge_same _ _ _ W') V')].
Qed.
Lemma differ_sym {E0 L} (c d : @claim E0 L) : Differ c d -> Differ d c.
Proof. intros [x y X Y N|N|N|W T|W B|W T|W B]; [exact (Df_who _ _ _ _ Y X (fun Q => N (eq_sym Q)))|apply Df_from; auto|apply Df_last; auto|now apply Df_past_|now apply Df_broken_|now apply Df_past|now apply Df_broken]. Qed.
Theorem breach_desync2 : Breach Facts -> Desync Deeds.
Proof.
  assert (Give : forall t1 t2 g l s, t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> In (g, l, s) (gives_ t)) by (intros t1 t2 g l s E I; rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left).
  assert (GF : forall t1 t2 g l s z0 e i a z f s', t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Bound2 t1 g z0 e -> In (i, a, z, f, s') (files_ t) -> Meet (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Differ (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Desync Deeds).
  { intros t1 t2 g l s z0 e i a z f s' E I C J (_ & M) D. cbn in M. destruct (file_or _ _ _ _ _ _ _ _ _ _ _ _ (Give _ _ _ _ _ E I) J E C M) as [(E1 & E2 & E3 & E4 & E5)|X]; [exfalso|exact X].
    apply (differ_not _ _ D). split; [discriminate|]. split; [exact E1|]. split; [exact E2|]. split; intros W; cbn in *; (split; [auto|auto; discriminate]). }
  assert (NoRe : forall m r, ~ Facts (Relays m r)) by (intros m r H; inversion H as [f N [H'|(? & ? & _ & H')]|]; subst; [exact (from_relays _ _ _ _ _ H')|discriminate H']).
  intros [c d A B M D|c d x y A Pc Pd Sc Sd X Y N|m q r A R _|m q r q' A R _ _|m q r q' q0 A R _ _ _|c x St Pc Sc X|m b b' A B N]; try (destruct (NoRe _ _ R)).
  - destruct (c_line c) eqn:Li.
    + assert (Li' : c_line d = true) by (destruct M; congruence). destruct (up_or _ A Li) as [Oc|Q]; [|exact Q]. destruct (up_or _ B Li') as [Od|Q]; [|exact Q]. destruct (differ_not _ _ D (up_agree _ S _ _ Oc Od M)).
    + assert (Li' : c_line d = false) by (destruct M; congruence).
      apply facts_say in A as [[A Pa]|[(a & n & _ & ->)|(t1 & t2 & g & l & s & z0 & e & Et & I & Cm & ->)]]; [|discriminate Li|]; (apply facts_say in B as [[B Pb]|[(a & n & _ & ->)|(u1 & u2 & g' & l' & s' & z1 & e' & Eu & I' & Cm' & ->)]]; [|discriminate Li'|]).
      * inversion A as [| |? ? ? ? ? ? ? ? ? ?|i a z f s I| | | |]; subst c; try discriminate Li; try discriminate Pa. inversion B as [| |? ? ? ? ? ? ? ? ? ?|i' a' z' f' s' I'| | | |]; subst d; try discriminate Li'; try discriminate Pb.
        exfalso. destruct M as [_ M]. cbn in M. destruct (h_turn _ S _ _ I I') as [Q|Q]; [injection Q as <- <- <- <- <-|destruct (h_file _ S _ _ _ _ _ I), (h_file _ S _ _ _ _ _ I'); lia]. apply (differ_not _ _ D). split; [cbn; congruence|]. repeat split; cbn; auto; discriminate.
      * inversion A as [| |? ? ? ? ? ? ? ? ? ?|i a z f s I| | | |]; subst c; try discriminate Li; try discriminate Pa. exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Eu I' Cm' I (meet_sym _ _ M) (differ_sym _ _ D)).
      * inversion B as [| |? ? ? ? ? ? ? ? ? ?|i' a' z' f' s' I'| | | |]; subst d; try discriminate Li'; try discriminate Pb. exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Et I Cm I' M D).
      * exfalso. pose proof (Give _ _ _ _ _ Et I) as J. pose proof (Give _ _ _ _ _ Eu I') as J'. destruct M as [_ M]. cbn in M. pose proof (bound_low _ _ _ _ (some_ _ (gives_in _ _ _ _ J)) Cm) as [Lc _]. pose proof (bound_low _ _ _ _ (some_ _ (gives_in _ _ _ _ J')) Cm') as [Lc' _].
        assert (g = g') as <- by (apply (sh_same _ S _ _ (Nat.max (ri_at g) (ri_at g')) (gives_in _ _ _ _ J) (gives_in _ _ _ _ J')); lia). assert (Q : (g, l, s) = (g, l', s')) by (exact (sh_give _ S _ _ J J' eq_refl)). injection Q as <- <-. apply (differ_not _ _ D). split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        split; intros W; cbn in *; [exact (bound_same _ _ _ _ _ _ _ _ _ (gives_in _ _ _ _ J) Et Eu Cm Cm' W)|exact (bound_same _ _ _ _ _ _ _ _ _ (gives_in _ _ _ _ J) Eu Et Cm' Cm W)].
  - inversion A as [f0 _ [A'|(? & ? & _ & A')] E0|]; subst f0; [|discriminate A']. inversion A' as [f B _ E1|g q0 Ig Fg [Em1 Em2 Eq1 Eq2]|]; [subst f; discriminate B|]. apply facts_say in Pc as [[Pc _]|[(? & ? & _ & ->)|(? & ? & ? & ? & ? & ? & ? & _ & _ & _ & ->)]]; [|discriminate X|discriminate X]. apply facts_say in Pd as [[Pd _]|[(? & ? & _ & ->)|(? & ? & ? & ? & ? & ? & ? & _ & _ & _ & ->)]]; [|discriminate Y|discriminate Y].
    inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s I'| | | |]; subst c; unfold Some_unit in *; cbn [c_line c_from c_to c_who] in *; try discriminate Em1; try discriminate X. injection X as ->.
    inversion Pd as [i y' Y'| | | | | | |]; subst d; cbn [c_line c_from c_to c_who] in *; try discriminate Eq1; try discriminate Y. injection Y as ->.
    right. right. left. subst a' q0. refine (DA_other _ _ _ _ _ (made_in _ (Q_made _ _ _ _ _ Ig Fg) eq_refl) (wire_in _ (H_asked t _ _ Y') eq_refl eq_refl) (wire_in _ (H_used t _ _ _ _ _ (ri_at g) I' ltac:(lia)) eq_refl eq_refl) (fun X => N (eq_sym X))).
  - inversion St as [f0 _ [St'|(? & ? & _ & St')] E0|]; subst f0; [|discriminate St']. inversion St' as [f B _ E1| |g Ig Fg [Em1 Em2]]; [subst f; discriminate B|]. apply facts_say in Pc as [[Pc _]|[(? & ? & _ & ->)|(? & ? & ? & ? & ? & ? & ? & _ & _ & _ & ->)]]; [|discriminate X|discriminate X].
    inversion Pc as [| |? ? g' l' s' ? ? ? I' ?|i a' z f s I'| | | |]; subst c; unfold Some_unit in *; cbn [c_line c_from c_to c_who] in *; try discriminate Em1; try discriminate X. subst a'.
    destruct (h_file _ S _ _ _ _ _ I') as [_ Lw]. pose proof Ig as Ig'. rewrite <- gives_gens in Ig'. apply in_map_iff in Ig' as ([[g0 l0] s0] & Eg & I). cbn in Eg. subst g0. pose proof (some_ _ Ig) as Lg.
    right. right. left. refine (DA_none _ _ _ _ _ (ri_at g) i (F_sent _ _ _ _ _ _ I : Deeds (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_)) _ (made_in _ (Q_none _ _ _ _ Ig Fg) eq_refl) (wire_in _ (H_used t _ _ _ _ _ (ri_at g) I' ltac:(lia)) eq_refl eq_refl)). lia.
  - assert (Ou : forall g s i z s', In (g, true, s) (gives_ t) -> In (i, ri_at g, z, true, s') (files_ t) -> ri_at g < z -> s <> s' -> Desync Deeds).
    { intros g s i z s' I J Lz X. right. right. right. exists (false, ri_at g), (fate_of true s), (fate_of true s'). split; [exact (wire_in _ (H_then_s t _ _ _ I) eq_refl eq_refl)|]. split; [exact (wire_in _ (H_then_c t _ _ _ _ _ J Lz) eq_refl eq_refl)|]. destruct s, s'; try discriminate; now destruct X. }
    inversion A as [f0 _ [A'|(? & ? & _ & A')] E0|]; subst f0; [|discriminate A']. inversion B as [f0 _ [B'|(? & ? & _ & B')] E0|]; subst f0; [|discriminate B']. clear A B. apply from_exits in A', B'. rename A' into A, B' into B.
    destruct (wire_exits _ _ _ A) as [(g & I & ->)|(i & a & z & I & L & ->)]; destruct (wire_exits _ _ _ B) as [(g' & I' & E')|(i' & a' & z' & I' & L' & E')]; injection E' as E'.
    + exfalso. assert (X : (g, true, b) = (g', true, b')) by (apply (sh_give _ S _ _ I I'); exact E'). apply N. now injection X.
    + subst a'. exact (Ou _ _ _ _ _ I I' L' N).
    + subst a. exact (Ou _ _ _ _ _ I' I L (fun Q => N (eq_sym Q))).
    + exfalso. subst a'. destruct (h_turn _ S _ _ I I') as [X|X]; [apply N; now injection X|]. destruct (h_file _ S _ _ _ _ _ I), (h_file _ S _ _ _ _ _ I'). lia.
Qed.

(** *** From a desync to a breach *)
Lemma got_up a z v : Deeds (Got true a z v) -> exists c, Facts (Says c) /\ c_line c = true /\ c_from c = a /\ c_to c = a + Nat.max 1 (z - a) /\ (v = true -> a < z /\ c_ext c = Whole).
Proof.
  intros H0. apply old_of in H0; [|reflexivity]. destruct H0 as [H%dgot|(a' & n & B & [= -> -> ->])].
  - inversion H as [| |t1 t2 a0 n f E0 I| | | | | | | | |]; subst a z v. eexists. split; [exact (fact_in _ (W_got _ _ _ _ _ _ E0 I) eq_refl eq_refl)|]. cbn. unfold over_. replace (a0 + n - a0) with n by lia. do 3 (split; [reflexivity|]). pose proof (proj2 (h_got _ S _ _ _ _ _ E0 I)) as Q. intros ->. specialize (Q eq_refl). split; [lia|reflexivity].
  - destruct (Ov _ _ B) as (Pn & _). exists (bind_ a' n). split; [apply N_old; [reflexivity|right; eauto]|]. unfold bind_. cbn [c_line c_from c_to c_ext]. do 2 (split; [reflexivity|]). split; [lia|]. intros _. split; [lia|reflexivity].
Qed.
Lemma put_up_ a z e : Deeds (Put true a z e) -> exists i, Facts (Says (Claim_ (Some i) true a z Whole true)) /\ a < z /\ e = Over.
Proof.
  intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. apply dput in H. inversion H as [i y N| | | | | | | | | | |]; subst. exists i. pose proof (h_ask _ S _ _ N). split; [exact (fact_in _ (W_req _ _ _ N) eq_refl eq_refl)|]. split; [lia|reflexivity].
Qed.
Lemma got_down a z v : Deeds (Got false a z v) -> a < z /\ exists i f s, In (i, a, z, f, s) (files_ t).
Proof. intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. apply dgot in H. inversion H; subst; eauto 6. Qed.
Lemma say_file i a z f s : In (i, a, z, f, s) (files_ t) -> Facts (Says (Claim_ (Some i) false a z Whole f)).
Proof. intros I. exact (fact_in _ (W_file _ _ _ _ _ _ I) eq_refl eq_refl). Qed.
Lemma say_give g l s z e : In (g, l, s) (gives_ t) -> Bound2 t g z e -> Facts (Says (Claim_ None false (ri_at g) z e l)).
Proof. intros I C. exact (N_give _ _ _ _ _ _ _ _ _ _ _ (eq_sym (app_nil_r t)) I C). Qed.
Lemma clash_from g l s i a z f s' : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g <> a -> Breach Facts.
Proof.
  intros I J M N. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. refine (Br_line _ _ _ (say_give _ _ _ _ _ I (B_sent t g ltac:(lia))) (say_file _ _ _ _ _ J) _ (Df_from _ _ _)); [split; [reflexivity|cbn [c_from c_to]; lia]|exact N].
Qed.
Lemma clash_less g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_at g < z -> z < Nat.min (stop g) (wrote_ t) -> Breach Facts.
Proof.
  intros I J L Q. refine (Br_line _ _ _ (say_give _ _ _ _ _ I (B_sent t g ltac:(lia))) (say_file _ _ _ _ _ J) _ _); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past_; [reflexivity|cbn [c_from c_to]; lia]].
Qed.
Lemma clash_next g l s i z f s' : In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> stop g < z -> Breach Facts.
Proof.
  intros I J L. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg. destruct (sh_at For _ S (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg).
  refine (clash_from _ _ _ _ _ _ _ _ I' J ltac:(lia) _). intros Ea. assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection X as -> _ _. lia.
Qed.
Lemma put_down a z e : Deeds (Put false a z e) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ z = Nat.min (stop g) (wrote_ t) /\ (e = Cut -> Bound2 t g z Broken).
Proof.
  intros H. inversion H as [d N G|g l s I|g l s I Fr L|g l s I N Sh|g l s I Fr Sh L V|g l s I Fr Sh L V]; subst; try discriminate; exists g, l, s; (split; [exact I|]); (split; [reflexivity|]); (split; [lia|]); try discriminate.
  intros _. now apply B_cut.
Qed.
Lemma made_down m q : Deeds (Made_at m q) -> exists g q0, In g (gens t) /\ For g q0 /\ m = (false, ri_at g) /\ q = (true, q0).
Proof. intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. inversion H as [d B _|g q0 Ig Fg|]; subst; [discriminate B|eauto 6]. Qed.
Lemma none_down m : Deeds (Made_unasked m) -> exists g, In g (gens t) /\ None_ g /\ m = (false, ri_at g).
Proof. intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. inversion H as [d B _| |g Ig Fg]; subst; [discriminate B|eauto]. Qed.
Lemma used_down_ p n : Deeds (Used p n) -> exists a z f s, In (n, a, z, f, s) (files_ t) /\ fst p = false /\ a <= snd p < z.
Proof. intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. apply dused in H. inversion H; subst; eauto 8. Qed.
Lemma asked_up q n : Deeds (Asked q n) -> exists y, nth_error (begun t) n = Some y /\ q = (true, qi_at y).
Proof. intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. apply dasked in H. inversion H; subst; eauto. Qed.
Lemma then_out b m x : Deeds (Then_ b m x) -> if b then exists i a z f s, In (i, a, z, f, s) (files_ t) /\ a < z /\ m = (false, a) /\ x = fate_of f s else exists g l s, In (g, l, s) (gives_ t) /\ m = (false, ri_at g) /\ x = fate_of l s.
Proof. intros H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. apply dthen in H. inversion H; subst; eauto 10. Qed.
Lemma gens_give g : In g (gens t) -> exists l s, In (g, l, s) (gives_ t).
Proof. intros I. rewrite <- gives_gens in I. apply in_map_iff in I as ([[g0 l] s] & <- & I). eauto. Qed.
(** Who uses an octet of a response that was made for another. *)
Lemma other_use g q0 p n n' : In g (gens t) -> For g q0 -> ri_at g <= p < stop g -> Deeds (Asked (true, q0) n) -> Deeds (Used (false, p) n') -> n <> n' -> Breach Facts.
Proof.
  intros Ig Fg Lp A U N. destruct (gens_give _ Ig) as (l & s & I). apply asked_up in A as (y & Y & [= ->]). apply used_down_ in U as (a & z & f & s' & J & _ & Lz). cbn in Lz. destruct (Nat.eq_dec (ri_at g) a) as [<-|X]; [|refine (clash_from _ _ _ _ _ _ _ _ I J _ X); lia]. pose proof (h_ask _ S _ _ Y) as Ly.
  refine (Br_answer _ (Claim_ (Some n') false (ri_at g) z Whole f) (Claim_ (Some n) true (qi_at y) (qi_at y + len (qi_text y)) Whole true) n' n (back_in _ (R_for _ _ _ _ _ Ig Fg) eq_refl) (say_file _ _ _ _ _ J) (fact_in _ (W_req _ _ _ Y) eq_refl eq_refl) _ _ eq_refl eq_refl (fun X => N (eq_sym X))); unfold Some_unit; cbn [c_from c_to]; lia.
Qed.
Theorem desync_breach2 : Desync Deeds -> Breach Facts.
Proof.
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct l.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & _). refine (Br_line _ _ _ P G _ (Df_from _ _ _)); [split; [now rewrite Li|cbn [c_from c_to]; lia]|cbn [c_from c_to]; lia].
    + apply put_down in P as (g & l & s & I & <- & Le & _). apply got_down in G as (Lg & i & f & s' & J). refine (clash_from _ _ _ _ _ _ _ _ I J _ _); lia.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & _). refine (Br_line _ _ _ P G _ (Df_from _ _ _)); [split; [now rewrite Li|cbn [c_from c_to]; lia]|cbn [c_from c_to]; lia].
    + apply put_down in P as (g & l & s & I & <- & Le & _). apply got_down in G as (Lg & i & f & s' & J). refine (clash_from _ _ _ _ _ _ _ _ I J _ _); lia.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & W). destruct (W eq_refl) as [L W']. refine (Br_line _ _ _ P G _ (Df_past_ _ _ W' _)); [split; [now rewrite Li|cbn [c_from c_to]; lia]|cbn [c_from c_to]; lia].
    + apply put_down in P as (g & l & s & I & <- & Le & _). apply got_down in G as (Lg & i & f & s' & J). refine (clash_less _ _ _ _ _ _ _ I J Lg _). lia.
    + apply put_up_ in P as (i & P & Lz & _). apply got_up in G as (c & G & Li & Fr & To & _). refine (Br_line _ _ _ P G _ _); [split; [now rewrite Li|cbn [c_from c_to]; lia]|apply Df_past; [reflexivity|cbn [c_from c_to]; lia]].
    + apply put_down in P as (g & l & s & I & <- & Le & _). apply got_down in G as (Lg & i & f & s' & J). destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. refine (clash_next _ _ _ _ _ _ _ I J _). lia.
    + apply put_up_ in P as (i & _ & _ & Q). discriminate Q.
    + apply put_down in P as (g & l & s & I & <- & Le & Q). apply got_down in G as (Lg & i & f & s' & J). refine (Br_line _ _ _ (say_give _ _ _ _ _ I (Q eq_refl)) (say_file _ _ _ _ _ J) _ _); [split; [reflexivity|cbn [c_from c_to]; lia]|now apply Df_broken_].
  - destruct D as (l & a & z & e & p & q & n & n' & P & Lp & Md & Ak & U & Ne). apply made_down in Md as (g & q0 & Ig & Fg & [= -> ->] & ->). apply put_down in P as (g' & l' & s & I & Ea & Le & _).
    assert (g' = g) as ->. { pose proof (some_ _ (gives_in _ _ _ _ I)). pose proof (some_ _ Ig). apply (sh_same _ S _ _ (ri_at g) (gives_in _ _ _ _ I) Ig); lia. }
    refine (other_use _ _ p _ _ Ig Fg _ Ak U Ne). lia.
  - assert (NoP : forall m r q, ~ Deeds (Passed m r q)). { intros m r q H. apply old_of in H; [|reflexivity]. apply deeds_only in H; [|discriminate]. inversion H as [d B X| |]; subst. inversion X. }
    destruct D as [m q n n' Md Ak U Ne|l a z e p n P Lp Mu U|m r0 q q' q0 P|m r0 q q' P|m r0 q P]; try (destruct (NoP _ _ _ P)).
    + apply made_down in Md as (g & q0 & Ig & Fg & -> & ->). pose proof (some_ _ Ig). refine (other_use _ _ (ri_at g) _ _ Ig Fg _ Ak U Ne). lia.
    + apply none_down in Mu as (g & Ig & Fg & [= -> ->]). apply put_down in P as (g' & l' & s & I & Ea & Le & _).
      assert (g' = g) as ->. { pose proof (some_ _ (gives_in _ _ _ _ I)). pose proof (some_ _ Ig). apply (sh_same _ S _ _ (ri_at g) (gives_in _ _ _ _ I) Ig); lia. }
      apply used_down_ in U as (a & z' & f & s' & J & _ & Lz). cbn in Lz. destruct (Nat.eq_dec (ri_at g) a) as [<-|X]; [|refine (clash_from _ _ _ _ _ _ _ _ I J _ X); lia].
      refine (Br_stray _ (Claim_ (Some n) false (ri_at g) z' Whole f) n (back_in _ (R_none _ _ _ _ Ig Fg) eq_refl) (say_file _ _ _ _ _ J) _ eq_refl). unfold Some_unit. cbn. lia.
  - destruct D as (m & x & y & A & A' & Ne). apply then_out in A as (g & l & s & I & -> & ->). apply then_out in A' as (i & a & z & f & s' & J & Lz & [= <-] & ->). pose proof (some_ _ (gives_in _ _ _ _ I)) as Lg. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw].
    destruct (Bool.bool_dec l f) as [<-|X].
    + destruct l; [|now destruct Ne]. refine (Br_out _ (false, ri_at g) s s' (fact_in _ (W_out_s _ _ _ I) eq_refl eq_refl) (fact_in _ (W_out_c _ _ _ _ _ J Lz) eq_refl eq_refl) _). intros ->. now apply Ne.
    + refine (Br_line _ _ _ (say_give _ _ _ _ _ I (B_sent t g ltac:(lia))) (say_file _ _ _ _ _ J) _ _); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_last; exact X].
Qed.
Theorem breach_exact2 : Breach Facts <-> Desync Deeds.
Proof. split; [exact breach_desync2|exact desync_breach2]. Qed.
Theorem core_exact2 : Core Facts <-> ~ Desync Deeds.
Proof. rewrite (breach_free Facts Nat.eq_dec Bool.bool_dec), breach_exact2. reflexivity. Qed.
End Conn.
