(** * SD-2.0-X: a response before its request, on HTTP/3 (SD2-F53)

    By the ruling on SD2-F53 such a response is put down as one for no
    request when it is made ([TRConn3.Unasked_at]).  That is no desync; nor
    is it one that the response arrives.  It is one, of attribution, when
    the client has it for the answer to a request; and a request that comes
    later on the same stream makes nothing good.

    - [attributed_is]: on a connection attribution goes wrong in this way
      and in no other;
    - [unused_core], [unused_fine] (A): where no such response is used, the
      core holds and there is no desync, of ends that conform else;
    - [first_use] (B): at the first use the deeds and the facts both say
      so, and neither did before; [attributed_stays]: it is so for good;
    - [asked_stays] (C): a response begun when its server had a part of the
      request is for that request, whatever comes later;
    - [held_], [taken_], [early_]: an execution of each. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRJust TRExact3 TRBreach TRBreach3 TRWay3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation made t i := (msgs false false 0 (full3 t false i)).

(** The client has an octet of it in the answer to its request. *)
Definition Astray3 (t : list cev) : Prop := exists i f z l h p, is_req i /\ In (f, z, l, h) (made t i) /\ Unasked_at t i f /\ f <= p < z /\ deeds3 t (Used ((i, false), p) i).
Theorem attributed_is t : D_attribution (deeds3 t) <-> Astray3 t.
Proof.
  split.
  - intros [m q n n' M A U N|l a z e p n P Lp M U|m r q q' q0 P|m r q q' P|m r q P]; try (inversion P; fail).
    + exfalso. inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
    + assert (Q : exists i, l = (i, false) /\ is_req i /\ Unasked_at t i a) by (inversion M; subst; eauto). destruct Q as (i & -> & Rq & Un). assert (n = i) as -> by (inversion U; subst; reflexivity).
      assert (I : exists la h, In (a, z, la, h) (made t i)). { inversion P as [up i0 f z0 la h _ I|up i0 f z0 la h _ _ I|up i0 f z0 _ _ _ I| | | | | | | |]; subst; eauto. apply In_nth_error in I as (k & Nk). apply ended3 in Nk as [_ Nk]. apply nth_error_In in Nk. eauto. }
      destruct I as (la & h & I). exists i, a, z, la, h, p. auto.
  - intros (i & f & z & l & h & p & Rq & I & Un & Lp & U). exact (DA_none _ _ _ _ _ _ _ (T_put _ _ _ _ _ _ _ Rq I) Lp (T_unasked _ _ _ _ _ _ Rq I Un) U).
Qed.

(** ** Only made, or only there *)
Theorem unused_core t s : CRun t s -> (forall w, Sound3 w (xs t)) -> Unmet t -> ~ Astray3 t -> Core (Conn3 t).
Proof.
  intros R Sd Un No. constructor.
  - intros c d Hc Hd [ML M]. apply (conn3_there _ _ R Sd Un) in Hc as (up & i & k & z & h & N & W & L & Le & Wh & Br). apply (conn3_there _ _ R Sd Un) in Hd as (up' & i' & k' & z' & h' & N' & W' & L' & Le' & Wh' & Br').
    rewrite L, L' in ML. injection ML as <- <-. destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') as [K _]. specialize (K ltac:(lia)). subst k'. rewrite N in N'. injection N' as Ef <- El <-. unfold Agree, Within. split; [intros x y X Y; rewrite (W _ X), (W' _ Y); reflexivity|]. split; [exact Ef|]. split; [exact El|]. split; intros Q.
    + destruct (Wh Q) as [-> F]. split; [exact Le'|]. intros B. destruct (Br' B) as [B1 B2]. exact (F ltac:(congruence) B2).
    + destruct (Wh' Q) as [-> F]. split; [exact Le|]. intros B. destruct (Br B) as [B1 B2]. exact (F ltac:(congruence) B2).
  - intros m q c d x y A Hc Hd Ec Ed _ _ Wc Wd. apply conn3_answers in A as (i & f & z & l & h & _ & _ & -> & -> & _). rewrite (conn3_spot _ _ _ _ _ Hc Ec _ Wc), (conn3_spot _ _ _ _ _ Hd Ed _ Wd). reflexivity.
  - intros m q r _ H. destruct (conn3_plain _ _ _ H).
  - intros m c H Hc Em Sc. apply conn3_stray in H as (i & f & z & l & h & Rq & I & -> & U). destruct (c_who c) as [x|] eqn:W; [exfalso|reflexivity]. unfold c_at in Em. injection Em as El Ef.
    assert (Ff : Full_frames t) by (intros w j y Iy; exact (proj2 (Sd w) j y Iy)).
    pose proof (put_some _ Ff false i _ _ _ _ I) as Fz. unfold Some_unit in Sc. apply No. exists i, f, z, l, h, f. split; [exact Rq|]. split; [exact I|]. split; [exact U|]. split; [lia|]. apply (used_ _ c i Hc El); [congruence|exact Sc|lia].
  - intros c d x Hc Hd Wc Wd El _ _ La. apply (conn3_there _ _ R Sd Un) in Hc as (up & i & k & z & h & N & W & L & _). apply (conn3_there _ _ R Sd Un) in Hd as (up' & i' & k' & z' & h' & N' & W' & L' & _).
    rewrite L, L' in El. injection El as <- <-. exact (proj2 (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') La).
  - intros m b b' H. inversion H.
Qed.
Theorem unused_fine t s : CRun t s -> (forall w, Sound3 w (xs t)) -> Unmet t -> (~ Desync (deeds3 t) <-> ~ Astray3 t) /\ (Core (Conn3 t) <-> ~ Astray3 t).
Proof.
  intros R Sd Un. assert (Ff : Full_frames t) by (intros w j y Iy; exact (proj2 (Sd w) j y Iy)).
  assert (A : ~ Desync (deeds3 t) -> ~ Astray3 t) by (intros N X; apply N; right; right; left; now apply attributed_is).
  assert (B : Core (Conn3 t) -> ~ Desync (deeds3 t)) by exact (exact_no_desync _ _ R Ff).
  pose proof (unused_core _ _ R Sd Un) as C. split; split; auto.
Qed.
(** Begun, written, there, and even read: not used as long as the client
    has not come upon a section that says what message it is. *)
Theorem unread_fine t i p : (forall d, Decodes AtClient i (xs t) d -> d 0 = None) -> (exists x l, heard AtClient i (xs t) = x :: l /\ exists b, snd x = UFrame (FHeaders b)) \/ heard AtClient i (xs t) = [] -> ~ deeds3 t (Used ((i, false), p) i).
Proof.
  intros D H U. inversion U as [| | | | | | | | | |i0 t1 t2 d f z la h p0 _ E De I Lp]; subst i0 p0. pose proof (D d De) as Z. rewrite E, xs_app, heard_app in H. destruct (heard AtClient i (xs t1)) as [|[txt u] r]; [destruct I|].
  destruct H as [(x & l & Q & b & B)|Q]; [|discriminate Q]. injection Q as <- _. cbn in B. subst u. cbn [msgs place spans3] in I. rewrite Z in I. destruct I.
Qed.

(** ** Used *)
Lemma written_more w i t t' j fs : written w i (xs t) j = Some fs -> written w i (xs (t ++ t')) j = Some fs.
Proof.
  unfold written. rewrite xs_app. unfold sayings. rewrite flat_map_app. intros H. rewrite nth_error_app1; [exact H|]. apply nth_error_Some. intros N. rewrite N in H. discriminate H.
Qed.
Lemma made_stays t t' i f z l h : In (f, z, l, h) (made t i) -> exists z' h', In (f, z', l, h') (made (t ++ t') i) /\ z <= z'.
Proof.
  intros I. apply In_nth_error in I as (k & N). unfold full3, wrote3 in *. rewrite (xs_app t t'), said_app.
  assert (B : Below (place 0 0 (written (wr false) i (xs t)) (said (wr false) i (xs t))) (place 0 0 (written (wr false) i (xs (t ++ t'))) (said (wr false) i (xs t) ++ said (wr false) i (xs t')))) by (apply place_below; intros j fs _ E; now apply written_more).
  destruct (msgs_up false false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) B (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & N' & Le & _). exists z', h'. split; [|exact Le]. rewrite <- xs_app. exact (nth_error_In _ _ N').
Qed.
Lemma used_stays t t' i p : deeds3 t (Used ((i, false), p) i) -> deeds3 (t ++ t') (Used ((i, false), p) i).
Proof.
  intros U. inversion U as [| | | | | | | | | |i0 t1 t2 d f z la h p0 Rq E De I Lp]; subst i0 p0. refine (T_used _ i t1 (t2 ++ t') d f z la h p Rq _ (decodes_then _ _ _ _ _ _ eq_refl De) I Lp). now rewrite E, <- app_assoc.
Qed.
Theorem attributed_stays t t' : D_attribution (deeds3 t) -> D_attribution (deeds3 (t ++ t')).
Proof.
  rewrite !attributed_is. intros (i & f & z & l & h & p & Rq & I & Un & Lp & U). destruct (made_stays t t' _ _ _ _ _ I) as (z' & h' & I' & Le). exists i, f, z', l, h', p. split; [exact Rq|]. split; [exact I'|]. split; [now apply unasked_stays|]. split; [lia|now apply used_stays].
Qed.
(** Both ends as they should be, but for this. *)
Theorem first_use t t' e s : CRun (t ++ e :: t') s -> (forall w, Sound3 w (xs t)) -> Unmet t -> Full_frames (t ++ e :: t') -> ~ Astray3 t -> Astray3 (t ++ [e]) ->
  (Core (Conn3 t) /\ ~ Desync (deeds3 t)) /\ (~ Core (Conn3 (t ++ [e])) /\ D_attribution (deeds3 (t ++ [e]))) /\ (~ Core (Conn3 (t ++ e :: t')) /\ D_attribution (deeds3 (t ++ e :: t'))).
Proof.
  intros R Sd Un Ff N A. destruct (crun_split _ _ _ R) as (s0 & R0). assert (Eq : t ++ e :: t' = (t ++ [e]) ++ t') by (now rewrite <- app_assoc). rewrite Eq in *. destruct (crun_split _ _ _ R) as (s1 & R1).
  assert (Ff1 : Full_frames (t ++ [e])) by (intros w i x I; apply (Ff w i x); rewrite (xs_app (t ++ [e])), said_app; apply in_or_app; now left).
  pose proof (proj2 (attributed_is _) A) as D. pose proof (attributed_stays _ t' D) as D'. destruct (unused_fine _ _ R0 Sd Un) as [F1 F2]. split; [split; [now apply F2|now apply F1]|]. split; (split; [|assumption]); intros C.
  - apply (exact_no_desync _ _ R1 Ff1 C). right. right. now left.
  - apply (exact_no_desync _ _ R Ff C). right. right. now left.
Qed.

(** ** For good *)
Theorem asked_stays t t' i f t1 : Full_frames (t ++ t') -> Starts_at t i f t1 -> Asked_by i t1 -> ~ Unasked_at (t ++ t') i f.
Proof.
  intros Ff (txt & u & fs & t2 & E & M & L) A. apply (early_asked _ i f t1 (Ff AtServer i)); [|exact A]. exists txt, u, fs, (t2 ++ t'). split; [|auto]. now rewrite E, <- app_assoc.
Qed.

(** ** An execution of each *)
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
From Stdlib Require String. Import String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
(** The server responds, and then the request comes and is read; the
    response arrives, and the client reads its first frame. *)
Definition made_ : list cev := [say_h 0; say_d 0; fin_ 0].
Definition held_ : list cev := made_ ++ say_q 0 x61 qa ++ get_q 0 x61 qa ++ [come 0 10; get_h 0].
Definition taken_ : list cev := held_ ++ [dec_h 0].
Lemma no_dec t : (forall e, In e (xs t) -> match e with XDec AtClient _ _ => False | _ => True end) -> forall i d, Decodes AtClient i (xs t) d -> d 0 = None.
Proof. intros H i d D. destruct (d 0) as [fs|] eqn:E; [|reflexivity]. destruct (D _ _ E) as (s & f & I & _). destruct (H _ I). Qed.
Theorem held_fine : CRun held_ (state_ held_) /\ deeds3 held_ (Made_unasked ((0, false), 0)) /\ Core (Conn3 held_) /\ ~ Desync (deeds3 held_) /\ Core (Conn3 made_) /\ ~ Desync (deeds3 made_).
Proof.
  assert (R : CRun held_ (state_ held_)) by (apply goes_; vm_compute; reflexivity). assert (R0 : CRun made_ (state_ made_)) by (apply goes_; vm_compute; reflexivity).
  assert (S : forall w, Sound3 w (xs held_)) by (intros []; sound3). assert (S0 : forall w, Sound3 w (xs made_)) by (intros []; sound3).
  assert (P : Unmet held_) by (apply prompted_unmet, promptb_right; vm_compute; reflexivity). assert (P0 : Unmet made_) by (apply prompted_unmet, promptb_right; vm_compute; reflexivity).
  assert (N : ~ Astray3 held_). { intros (i & f & z & l & h & p & _ & I & _ & _ & U). revert U. apply unread_fine; [apply no_dec; intros e Ie; vm_compute in Ie; repeat (destruct Ie as [<-|Ie]; [exact Logic.I|]); destruct Ie|]. destruct i as [|i]; [left; vm_compute; eauto|right; vm_compute; reflexivity]. }
  assert (N0 : ~ Astray3 made_). { intros (i & f & z & l & h & p & _ & _ & _ & _ & U). revert U. apply unread_fine; [apply no_dec; intros e Ie; vm_compute in Ie; repeat (destruct Ie as [<-|Ie]; [exact Logic.I|]); destruct Ie|right; reflexivity]. }
  destruct (unused_fine _ _ R S P) as [A B], (unused_fine _ _ R0 S0 P0) as [A0 B0]. split; [exact R|]. split; [|split; [now apply B|split; [now apply A|split; [now apply B0|now apply A0]]]].
  refine (T_unasked held_ 0 0 10 true false _ _ _); [reflexivity|vm_compute; now left|]. exists []. split; [eexists _, _, _, _; repeat split|intros (x & [] & _)].
Qed.
Theorem taken_astray : CRun taken_ (state_ taken_) /\ ~ Core (Conn3 taken_) /\ D_attribution (deeds3 taken_) /\ forall t s, CRun (taken_ ++ t) s -> Full_frames (taken_ ++ t) -> ~ Core (Conn3 (taken_ ++ t)) /\ D_attribution (deeds3 (taken_ ++ t)).
Proof.
  assert (R : CRun taken_ (state_ taken_)) by (apply goes_; vm_compute; reflexivity).
  assert (A : D_attribution (deeds3 taken_)).
  { apply attributed_is. exists 0, 0, 10, true, false, 0. split; [reflexivity|]. split; [vm_compute; now left|]. split; [exists []; split; [eexists _, _, _, _; repeat split|intros (x & [] & _)]|]. split; [lia|].
    refine (T_used taken_ 0 taken_ [] (d_as ok_fs) 0 5 true false 0 _ _ _ _ _); [reflexivity|symmetry; apply app_nil_r|apply (dec_is _ _ (sec_ 0 blk_ok)); [vm_compute; tauto|reflexivity]|vm_compute; now left|lia]. }
  assert (G : forall t s, CRun (taken_ ++ t) s -> Full_frames (taken_ ++ t) -> ~ Core (Conn3 (taken_ ++ t)) /\ D_attribution (deeds3 (taken_ ++ t))).
  { intros t s Rt Ff. pose proof (attributed_stays _ t A) as D. split; [|exact D]. intros C. apply (exact_no_desync _ _ Rt Ff C). right. right. now left. }
  split; [exact R|]. destruct (G [] (state_ taken_)) as [C _]; [now rewrite app_nil_r|rewrite app_nil_r; full_|]. rewrite app_nil_r in C. auto.
Qed.
(** The server has the head of a request, whose content is on its way, and
    responds; the client has that for its answer, and then goes on. *)
Definition say_c : cev := CX (XSay AtClient 0 data_t (UFrame (FData (HFUri.B "abc"))) None).
Definition early_ : list cev := [CX (XSay AtClient 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61))) (Some (fields2 qa))); CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61)))); CX (XDec AtServer (Deliver (sec_ 0 (blk_ x61)) (fields2 qa) None) 0)]
  ++ [say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0]
  ++ [say_c; CX (XFin AtClient 0); CX (XArrive AtClient 0 5); CX (XRead AtServer 0 data_t (UFrame (FData (HFUri.B "abc")))); CEnd AtServer 0; CDone AtServer 0].
Theorem early_fine : CRun early_ (state_ early_) /\ (exists t1, Starts_at early_ 0 0 t1 /\ Asked_by 0 t1 /\ ~ Asked_whole 0 t1) /\ deeds3 early_ (Made_at ((0, false), 0) ((0, true), 0)) /\ Core (Conn3 early_) /\ ~ Desync (deeds3 early_).
Proof.
  assert (R : CRun early_ (state_ early_)) by (apply goes_; vm_compute; reflexivity). assert (S : forall w, Sound3 w (xs early_)) by (intros []; sound3).
  assert (P : Unmet early_) by (apply prompted_unmet, promptb_right; vm_compute; reflexivity). assert (T : In_turn early_) by (apply in_turn; vm_compute; reflexivity).
  assert (N : ~ Astray3 early_) by (intros (i & f & z & l & h & p & Rq & _ & U & _); exact (T _ _ Rq U)). destruct (unused_fine _ _ R S P) as [A B].
  split; [exact R|]. split; [|split; [|split; [now apply B|now apply A]]].
  - exists (firstn 4 early_). split; [eexists _, _, _, _; repeat split|]. split; [eexists; split; [vm_compute; now left|reflexivity]|]. intros (_ & I). vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
  - refine (T_made early_ 0 0 10 true false _ _ (T _ _ _)); [reflexivity|vm_compute; now left|reflexivity].
Qed.
