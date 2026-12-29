(** * SD-2.0-X: units that were in no message, on HTTP/3 (SD2-F54)

    The octets that a reader has are the first of those written
    ([HFXH3Free.read_octets]): one that was never written is not read, and
    that is the transport's contract.  One that was written, in a frame of
    no message, may still be read as a part of one, where the two ends
    differ over what a frame is.

    - [Took3], [Unsent3]: [TRUnits] of a connection.  A unit is an octet of
      a half of a stream, by its place; what it holds is no matter;
    - [src3_exact], [src3_core]: a breach is a desync and back, with these;
    - [unsent_stays], [unsourced_then]: F54-B.  It is settled when the
      octet is read whether its peer had it in a message, and nothing that
      comes later undoes it;
    - [ghost_out]: [TRWay3.ghost_] is one; [misread_same]: whatever a
      reader has for the content of a frame, that is no matter to it, and
      [other_text] is an execution (F54-A);
    - [sound_sourced]: of ends that have the frames as written there is
      none. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRExact3 TRBreach TRBreach3 TRWay3 TRAhead3 TRUnits.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The octets that are in a message *)
Definition In_message (l : list (bytes * unit3)) (p : nat) : Prop := exists v txt u w, l = v ++ (txt, u) :: w /\ of_message u = true /\ len (octets v) <= p < len (octets v) + len txt.
Fixpoint in_message (a : nat) (l : list (bytes * unit3)) (p : nat) : bool := match l with [] => false | (txt, u) :: r => of_message u && (a <=? p) && (p <? a + len txt) || in_message (a + len txt) r p end.
Lemma in_message_is l p : forall a, in_message a l p = true <-> exists v txt u w, l = v ++ (txt, u) :: w /\ of_message u = true /\ a + len (octets v) <= p < a + len (octets v) + len txt.
Proof.
  induction l as [|[txt u] l IH]; intros a; cbn [in_message]; [split; [discriminate|intros ([|? ?] & ? & ? & ? & E & _); discriminate E]|]. rewrite orb_true_iff, !andb_true_iff, Nat.leb_le, Nat.ltb_lt, IH. split.
  - intros [((M & L) & L')|(v & t & x & w & -> & M & L)]; [exists [], txt, u, l; cbn; repeat split; auto; lia|]. exists ((txt, u) :: v), t, x, w. split; [reflexivity|]. split; [exact M|]. change (octets ((txt, u) :: v)) with (txt ++ octets v). rewrite length_app. lia.
  - intros ([|y v] & t & x & w & E & M & L); cbn [app] in E; inversion E; subst.
    + cbn in L. left. repeat split; auto; lia.
    + right. exists v, t, x, w. split; [reflexivity|]. split; [exact M|]. change (octets ((txt, u) :: v)) with (txt ++ octets v) in L. rewrite length_app in L. lia.
Qed.
Lemma in_message_dec l p : In_message l p <-> in_message 0 l p = true.
Proof. rewrite in_message_is. reflexivity. Qed.
Lemma in_message_app l r p : p < len (octets l) -> (In_message (l ++ r) p <-> In_message l p).
Proof.
  intros L. rewrite !in_message_dec. assert (H : forall a, p < a + len (octets l) -> in_message a (l ++ r) p = in_message a l p); [|now rewrite (H 0 L)]. clear L.
  induction l as [|[txt u] l IH]; intros a L.
  - cbn [app in_message]. cbn in L. destruct (in_message a r p) eqn:E; [|reflexivity]. apply in_message_is in E as (? & ? & ? & ? & _ & _ & X). lia.
  - cbn [app in_message]. change (octets ((txt, u) :: l)) with (txt ++ octets l) in L. rewrite length_app in L. now rewrite IH by lia.
Qed.
Lemma in_message_low l p : In_message l p -> p < len (octets l).
Proof. intros (v & txt & u & w & -> & _ & L). rewrite octets_app, length_app. change (octets ((txt, u) :: w)) with (txt ++ octets w). rewrite length_app. lia. Qed.

(** ** On a connection *)
Section Conn.
Variable t : list cev.
Definition Took3 (l : line3) (p n : nat) : Prop := is_req (fst l) /\ n = fst l /\ In_message (heard (rdr (snd l)) (fst l) (xs t)) p.
Definition Unsent3 (l : line3) (p : nat) : Prop := p < len (octets (said (wr (snd l)) (fst l) (xs t))) /\ ~ In_message (said (wr (snd l)) (fst l) (xs t)) p.
Lemma took3_one l p n n' : Took3 l p n -> Took3 l p n' -> n = n'.
Proof. intros (_ & -> & _) (_ & -> & _). reflexivity. Qed.
Definition Src3 := With_units (Conn3 t) Took3 Unsent3.
Definition Desync3 : Prop := Desync_u (deeds3 t) Took3 Unsent3.
End Conn.
Theorem src3_exact t s : CRun t s -> Full_frames t -> One_way t -> Done_then t -> (Breach (Src3 t) <-> Desync3 t).
Proof. intros R Ff Ow Dt. exact (units_exact _ _ _ _ (took3_one t) (breach3_exact _ _ R Ff Ow Dt)). Qed.
Theorem src3_core t s : CRun t s -> Full_frames t -> One_way t -> Done_then t -> (Core (Src3 t) <-> ~ Desync3 t).
Proof. intros R Ff Ow Dt. exact (units_core _ _ _ _ (took3_one t) (exact3 _ _ R Ow Dt Ff)). Qed.
Lemma cprefix t t' s : CRun (t ++ t') s -> exists s1, CRun t s1.
Proof. exact (crun_split t' t s). Qed.
Lemma took_written t s l p n : CRun t s -> Took3 t l p n -> p < len (octets (said (wr (snd l)) (fst l) (xs t))).
Proof. intros R (_ & _ & I). apply in_message_low in I. pose proof (heard_less t s (snd l) (fst l) t [] R (eq_sym (app_nil_r t))). lia. Qed.
(** Taken by then, and in no message of its peer by then: that is all. *)
Theorem unsourced_then t s l p n t1 t2 : CRun t s -> t = t1 ++ t2 -> Took3 t1 l p n -> (Unsent3 t l p <-> ~ In_message (said (wr (snd l)) (fst l) (xs t1)) p).
Proof.
  intros R -> T. destruct (cprefix _ _ _ R) as (s1 & R1). pose proof (took_written _ _ _ _ _ R1 T) as L. unfold Unsent3. rewrite xs_app, said_app, octets_app, length_app, (in_message_app _ _ _ L). split; [tauto|intros N; split; [lia|exact N]].
Qed.
Lemma took_stays t t' l p n : Took3 t l p n -> Took3 (t ++ t') l p n.
Proof. intros (Rq & E & I). split; [exact Rq|]. split; [exact E|]. rewrite xs_app, heard_app. apply in_message_app; [exact (in_message_low _ _ I)|exact I]. Qed.
Lemma unsent_stays t t' l p : Unsent3 t l p -> Unsent3 (t ++ t') l p.
Proof. intros (L & N). unfold Unsent3. rewrite xs_app, said_app, octets_app, length_app, (in_message_app _ _ _ L). split; [lia|exact N]. Qed.
Theorem unsourced_stays t t' : D_unsourced (Took3 t) (Unsent3 t) -> D_unsourced (Took3 (t ++ t')) (Unsent3 (t ++ t')) /\ Desync3 (t ++ t') /\ ~ Core (Src3 (t ++ t')).
Proof.
  intros (l & p & n & T & U). assert (D : D_unsourced (Took3 (t ++ t')) (Unsent3 (t ++ t'))) by (exists l, p, n; split; [now apply took_stays|now apply unsent_stays]).
  split; [exact D|]. split; [left; now right|]. apply breach_out. apply (units_breach _ _ _ (took3_one _)). now right.
Qed.
(** The requirement as it was put: whatever is taken was there. *)
Theorem all_sourced t s : CRun t s -> (~ D_unsourced (Took3 t) (Unsent3 t) <-> forall l p n t1 t2, t = t1 ++ t2 -> Took3 t1 l p n -> In_message (said (wr (snd l)) (fst l) (xs t1)) p).
Proof.
  intros R. split.
  - intros N l p n t1 t2 E T. apply in_message_dec. destruct (in_message 0 _ p) eqn:Q; [reflexivity|]. destruct N. exists l, p, n. split; [rewrite E; now apply took_stays|]. apply (unsourced_then _ _ _ _ _ _ _ R E T). rewrite in_message_dec, Q. discriminate.
  - intros H (l & p & n & T & (_ & U)). apply U. exact (H l p n t [] (eq_sym (app_nil_r t)) T).
Qed.

(** ** F54: two executions *)
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
From Stdlib Require String. Import String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Theorem ghost_out : CRun ghost_ (state_ ghost_) /\ Took3 ghost_ (0, false) 0 0 /\ Unsent3 ghost_ (0, false) 0 /\ Desync3 ghost_ /\ Breach (Src3 ghost_) /\ ~ Desync (deeds3 ghost_).
Proof.
  assert (T : Took3 ghost_ (0, false) 0 0) by (split; [reflexivity|]; split; [reflexivity|]; apply in_message_dec; vm_compute; reflexivity).
  assert (U : Unsent3 ghost_ (0, false) 0) by (split; [vm_compute; lia|]; rewrite in_message_dec; vm_compute; discriminate).
  assert (D : D_unsourced (Took3 ghost_) (Unsent3 ghost_)) by (exists (0, false), 0, 0; auto).
  split; [exact ghost_run|]. split; [exact T|]. split; [exact U|]. split; [left; now right|]. split; [apply (units_breach _ _ _ (took3_one _)); now right|exact ghost_fine].
Qed.
(** Where each end has the frames as they were written there is none. *)
Theorem sound_sourced t : (forall w, Sound3 w (xs t)) -> ~ D_unsourced (Took3 t) (Unsent3 t).
Proof.
  intros Sd ([i up] & p & n & (_ & _ & I) & _ & N). cbn [fst snd] in *. destruct (read_part t Sd up i t [] (eq_sym (app_nil_r t))) as (r & E). apply N. rewrite E. apply in_message_app; [exact (in_message_low _ _ I)|exact I].
Qed.

(** ** What a unit holds is no matter
    A reader takes the content of its DATA frames for another, [f]. *)
Section Other.
Variable f : side -> nat -> bytes -> bytes.
Definition oth (u : bytes -> bytes) (x : bytes * unit3) : bytes * unit3 := match x with (txt, UFrame (FData b)) => (txt, UFrame (FData (u b))) | _ => x end.
Definition misread (e : cev) : cev := match e with CX (XRead w i txt (UFrame (FData b))) => CX (XRead w i txt (UFrame (FData (f w i b)))) | _ => e end.
Definition blank (l : list piece) : list piece := map (fun x => match x with (a, z, PData _) => (a, z, PData []) | _ => x end) l.
Lemma blank_stop l : forall z, stop z (blank l) = stop z l.
Proof. induction l as [|[[a z0] [o|b]] l IH]; intros z; [reflexivity|..]; exact (IH _). Qed.
Lemma blank_msgs up e x l : msgs up e x (blank l) = msgs up e x l.
Proof.
  destruct up; cbn [msgs].
  - destruct l as [|[[a z] [o|b]] l]; [reflexivity|..]; cbn [blank map]; fold (blank l); now rewrite blank_stop.
  - induction l as [|[[a z] [[fs|]|b]] l IH]; [reflexivity|..]; cbn [blank map spans3]; fold (blank l); rewrite ?IH, ?blank_stop; reflexivity.
Qed.
Lemma oth_place u d l : forall a n, blank (place a n d (map (oth u) l)) = blank (place a n d l).
Proof. induction l as [|[txt [ty|[]|c|g]] l IH]; intros a n; cbn [map oth place blank]; try exact (IH _ _); try reflexivity; f_equal; exact (IH _ _). Qed.
Lemma oth_msgs u d up e x l a n : msgs up e x (place a n d (map (oth u) l)) = msgs up e x (place a n d l).
Proof. now rewrite <- blank_msgs, oth_place, blank_msgs. Qed.
Lemma oth_octets u l : octets (map (oth u) l) = octets l.
Proof. induction l as [|[txt [ty|[]|c|g]] l IH]; [reflexivity|..]; cbn [map oth]; match goal with |- octets ((?a, ?b) :: ?r) = octets ((_, ?c) :: ?q) => change (a ++ octets r = a ++ octets q) end; now rewrite IH. Qed.
Lemma oth_in u l p : forall a, in_message a (map (oth u) l) p = in_message a l p.
Proof. induction l as [|[txt [ty|[]|c|g]] l IH]; intros a; cbn [map oth in_message]; try rewrite IH; reflexivity. Qed.
Lemma mis_xs t : forall x, match x with XRead _ _ _ (UFrame (FData _)) => False | _ => True end -> (In x (xs (map misread t)) <-> In x (xs t)).
Proof.
  intros x N. induction t as [|e t IH]; [tauto|]. assert (Q : forall e l, xs (e :: l) = xs [e] ++ xs l) by (intros e0 l; exact (xs_app [e0] l)). cbn [map]. rewrite (Q (misread e)), (Q e), !in_app_iff, IH.
  destruct e as [[| |w i txt [ty|[]|c|g]| | | | | |]| |]; cbn; try tauto. split; intros [[<-|[]]|I]; try destruct N; auto.
Qed.
Lemma mis_said w i t : said w i (xs (map misread t)) = said w i (xs t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (map misread (e :: t)) with ([misread e] ++ map misread t). change (e :: t) with ([e] ++ t). rewrite !xs_app, !said_app, IH. f_equal. destruct e as [[| |? ? ? [|[]| |]| | | | | |]| |]; reflexivity. Qed.
Lemma mis_sayings w i t : sayings w i (xs (map misread t)) = sayings w i (xs t).
Proof. assert (A : forall l l', sayings w i (l ++ l') = sayings w i l ++ sayings w i l') by (intros l l'; apply flat_map_app). induction t as [|e t IH]; [reflexivity|]. change (map misread (e :: t)) with ([misread e] ++ map misread t). change (e :: t) with ([e] ++ t). rewrite !xs_app, !A, IH. f_equal. destruct e as [[| |? ? ? [|[]| |]| | | | | |]| |]; reflexivity. Qed.
Lemma mis_heard w i t : heard w i (xs (map misread t)) = map (oth (f w i)) (heard w i (xs t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (map misread (e :: t)) with ([misread e] ++ map misread t). change (e :: t) with ([e] ++ t). rewrite !xs_app, !heard_app, IH, map_app. f_equal.
  destruct e as [[| |w0 i0 txt u| | | | | |]| |]; try reflexivity. assert (E : misread (CX (XRead w0 i0 txt u)) = CX (XRead w0 i0 txt (snd (oth (f w0 i0) (txt, u))))) by (destruct u as [ty|[]|c|g]; reflexivity). rewrite E. cbn. destruct (same_side w0 w && (i0 =? i)) eqn:S; [|reflexivity].
  apply andb_true_iff in S as [S1 S2]. apply same_side_iff in S1 as ->. apply Nat.eqb_eq in S2 as ->. cbn. destruct u as [ty|[]|c|g]; reflexivity.
Qed.
Lemma mis_full t up i : full3 (map misread t) up i = full3 t up i.
Proof. unfold full3, wrote3, written. now rewrite mis_said, mis_sayings. Qed.
Lemma mis_dec t w i d : Decodes w i (xs (map misread t)) d <-> Decodes w i (xs t) d.
Proof. split; intros D j fs E; destruct (D j fs E) as (s & g & I & S); exists s, g; (split; [|exact S]); now apply (mis_xs t (XDec w (Deliver s fs g) j) Logic.I). Qed.
Lemma mis_asked t i : Asked_by i (map misread t) <-> Asked_by i t.
Proof.
  unfold Asked_by. rewrite mis_heard. split.
  - intros (x & I & M). apply in_map_iff in I as (y & <- & I). exists y. split; [exact I|]. destruct y as [txt [ty|[]|c|g]]; exact M.
  - intros (y & I & M). exists (oth (f AtServer i) y). split; [now apply in_map|]. destruct y as [txt [ty|[]|c|g]]; exact M.
Qed.
Lemma mis_say e i txt u fs : misread e = CX (XSay AtServer i txt u fs) -> e = CX (XSay AtServer i txt u fs).
Proof. destruct e as [[| |? ? ? [|[]| |]| | | | | |]| |]; cbn; intros H; try discriminate H; exact H. Qed.
Lemma mis_unasked t i a : Unasked_at (map misread t) i a <-> Unasked_at t i a.
Proof.
  split.
  - intros (t1 & (txt & u & fs & t2 & E & M & L) & N). apply map_eq_app in E as (l1 & l2 & -> & <- & E). apply map_eq_cons in E as (e & l3 & -> & E & <-). apply mis_say in E as ->. exists l1. rewrite mis_said in L. rewrite mis_asked in N. split; [|exact N]. exists txt, u, fs, l3. auto.
  - intros (t1 & (txt & u & fs & t2 & -> & M & L) & N). exists (map misread t1). rewrite mis_asked. split; [|exact N]. exists txt, u, fs, (map misread t2). rewrite map_app, mis_said. auto.
Qed.
Lemma mis_read up e i d t1 : msgs up e 0 (place 0 0 d (heard (rdr up) i (xs (map misread t1)))) = msgs up e 0 (place 0 0 d (heard (rdr up) i (xs t1))).
Proof. now rewrite mis_heard, oth_msgs. Qed.
Lemma mis_done e w i : misread e = CDone w i -> e = CDone w i.
Proof. destruct e as [[| |? ? ? [|[]| |]| | | | | |]| |]; cbn; intros H; try discriminate H; exact H. Qed.
Theorem misread_deeds t d : deeds3 (map misread t) d <-> deeds3 t d.
Proof.
  split.
  - intros H. inversion H as [up i a z l h Rq I|up i a z l h Rq J I|up i a z Rq J N I|up i a z l h Rq I|i a z l h Rq I|i a z l h Rq I U|i a z l h Rq I U|up i t1 t2 d0 a z l h Rq E D I Lt|up i t1 t2 d0 a z l h Rq E D I Lt|up i t1 t2 d0 a z l h Rq E D I Lt|i t1 t2 d0 a z l h p Rq E D I Lt]; subst.
    all: try rewrite mis_full in I; try rewrite mis_unasked in U; try (apply (proj1 (mis_dec t _ _ _)) in D; apply map_eq_app in E as (l1 & l2 & -> & <- & E)).
    + eapply T_put; eauto.
    + apply (proj1 (mis_xs t (XFin _ _) Logic.I)) in J. exact (T_fin _ _ _ _ _ _ _ Rq J I).
    + apply (proj1 (mis_xs t (XReset _ _) Logic.I)) in J. refine (T_cut _ _ _ _ _ Rq J _ I). intros K. apply N. exact (proj2 (mis_xs t (XFin _ _) Logic.I) K).
    + eapply T_then_w; eauto.
    + eapply T_asked; eauto.
    + eapply T_made; eauto.
    + eapply T_unasked; eauto.
    + rewrite (mis_read up) in I. eapply T_got; eauto.
    + rewrite (mis_read up) in I. apply map_eq_cons in E as (e & l3 & -> & E & <-). apply mis_done in E as ->. eapply T_done; eauto.
    + rewrite (mis_read up) in I. eapply T_then_r; eauto.
    + pose proof (mis_read false false i d0 l1) as Q. change (rdr false) with AtClient in Q. rewrite Q in I. eapply T_used; eauto.
  - intros H. inversion H as [up i a z l h Rq I|up i a z l h Rq J I|up i a z Rq J N I|up i a z l h Rq I|i a z l h Rq I|i a z l h Rq I U|i a z l h Rq I U|up i t1 t2 d0 a z l h Rq E D I Lt|up i t1 t2 d0 a z l h Rq E D I Lt|up i t1 t2 d0 a z l h Rq E D I Lt|i t1 t2 d0 a z l h p Rq E D I Lt]; subst.
    all: try rewrite <- mis_full in I; try rewrite <- mis_unasked in U; try apply (proj2 (mis_dec _ _ _ _)) in D.
    + eapply T_put; eauto.
    + eapply T_fin; eauto. exact (proj2 (mis_xs t (XFin _ _) Logic.I) J).
    + refine (T_cut _ _ _ _ _ Rq _ _ I); [exact (proj2 (mis_xs t (XReset _ _) Logic.I) J)|]. intros K. apply N. exact (proj1 (mis_xs t (XFin _ _) Logic.I) K).
    + eapply T_then_w; eauto.
    + eapply T_asked; eauto.
    + eapply T_made; eauto.
    + eapply T_unasked; eauto.
    + rewrite <- (mis_read up) in I. exact (T_got _ up i (map misread t1) (map misread t2) d0 a z l h Rq (map_app misread t1 _) D I Lt).
    + rewrite <- (mis_read up) in I. exact (T_done _ up i (map misread t1) (map misread t2) d0 a z l h Rq (map_app misread t1 (CDone (rdr up) i :: t2)) D I Lt).
    + rewrite <- (mis_read up) in I. exact (T_then_r _ up i (map misread t1) (map misread t2) d0 a z l h Rq (map_app misread t1 _) D I Lt).
    + pose proof (mis_read false false i d0 t1) as Q. change (rdr false) with AtClient in Q. rewrite <- Q in I. exact (T_used _ i (map misread t1) (map misread t2) d0 a z l h p Rq (map_app misread t1 _) D I Lt).
Qed.
Theorem misread_same t : Desync3 (map misread t) <-> Desync3 t.
Proof.
  assert (T : forall l p n, Took3 (map misread t) l p n <-> Took3 t l p n) by (intros l p n; unfold Took3; rewrite !in_message_dec, mis_heard, oth_in; reflexivity).
  assert (U : forall l p, Unsent3 (map misread t) l p <-> Unsent3 t l p) by (intros l p; unfold Unsent3; rewrite mis_said; reflexivity).
  assert (Un : D_unsourced (Took3 (map misread t)) (Unsent3 (map misread t)) <-> D_unsourced (Took3 t) (Unsent3 t)) by (unfold D_unsourced; split; intros (l & p & n & A & B); exists l, p, n; (split; [now apply T|now apply U])).
  unfold Desync3. rewrite !desync_u_is, Un. split; (intros [D|D]; [left|now right]); refine (desync_more _ _ _ D); intros d; apply misread_deeds.
Qed.
End Other.
(** The client of [TRAhead3.early_] has other octets for the content of
    the response: the same units, and no desync. *)
Definition xyz : list cev := map (misread (fun _ _ _ => HFUri.B "xyz")) early_.
Theorem other_text : CRun xyz (state_ xyz) /\ ~ Desync3 xyz /\ octets (heard AtClient 0 (xs xyz)) = octets (said AtServer 0 (xs xyz)) /\ heard AtClient 0 (xs xyz) <> said AtServer 0 (xs xyz).
Proof.
  split; [apply goes_; vm_compute; reflexivity|]. split; [|split; [vm_compute; reflexivity|vm_compute; discriminate]]. unfold xyz. rewrite misread_same. unfold Desync3. rewrite desync_u_is. intros [D|D].
  - exact (proj2 (proj2 (proj2 (proj2 early_fine))) D).
  - revert D. apply sound_sourced. intros []; sound3.
Qed.
