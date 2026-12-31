(** * IV1100 (file DeltaClose): a response of which every octet is made is
      over, and a reader may read it whole

    [DeltaMixTab] tells a response of HAProxy as under way ([FGoing]) until
    the step in which the program leaves it.  In between there are moments
    when every octet of it is made.  If the client's side ends then, the
    response is told as given up, and yet its receiver has all of it.  That
    is a matter of the table, not of the programs.

    - [close]: a table in which such a response is told as made to its end.
      It is in order ([sound_close], [sound_close_w]) and goes on as before
      ([on_close], [on_close_w]);
    - [Did_w]: the deeds of [DeltaPend.Did_g], and what the client reads
      whole: [Got] of all octets, whole;
    - [no_desync_w]: with these there is no desync.

    Tables and facts only; no program is named.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaFactTR DeltaHalf DeltaGiveUp DeltaTable DeltaPend DeltaPendTab.
From FvHttp Require TRCommon TRDesync TRUnits TRHistMade.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition item_of (g : going) : item := (go_no g, go_fin g, go_text g).
Definition close (f : bool) (T : tab) : tab := match f, r_go T with
  | true, Some g => Tab (a_us T) (a_z T) (a_c T) (a_n T) (fun c => match c with Front => r_l T Front ++ [item_of g] | Back => r_l T Back end) (r_z T) (r_c T) (r_n T) (r_shut T) None (r_fr T) (t_fw T) (t_src T)
  | _, _ => T end.
Lemma close_no T : close false T = T. Proof. reflexivity. Qed.
Lemma close_src f T : t_src (close f T) = t_src T. Proof. unfold close. destruct f, (r_go T); reflexivity. Qed.
Lemma close_us f T : a_us (close f T) = a_us T. Proof. unfold close. destruct f, (r_go T); reflexivity. Qed.
Lemma close_z f T : a_z (close f T) = a_z T. Proof. unfold close. destruct f, (r_go T); reflexivity. Qed.
Lemma close_c f T : a_c (close f T) = a_c T. Proof. unfold close. destruct f, (r_go T); reflexivity. Qed.
Lemma close_trim f T : trim (close f T) = close f (trim T).
Proof. unfold close, trim, base. destruct f; [|reflexivity]. cbn. destruct (r_go T) eqn:E; cbn; rewrite ?E; reflexivity. Qed.

Theorem sound_close f T : Sound_t T -> Sound_t (close f T).
Proof.
  intros S. unfold close. destruct f; [|exact S]. destruct (r_go T) as [g|] eqn:G; [|exact S]. destruct S as [S1 S2 S3 S4 S5 S6 S7 S8 S9 S10]. destruct (S7 g G) as (G1 & G2 & G3). rewrite G in S6.
  constructor; cbn [a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; auto.
  - intros [|] x I; [|exact (S4 Back x I)]. apply in_app_or in I as [I|[<-|[]]]; [exact (S4 Front x I)|exact G3].
  - destruct S6 as (X & Y). split; [exact X|]. unfold txs in *. cbn in Y |- *. rewrite map_app, concat_app, length_app. unfold item_of. cbn. rewrite app_nil_r, Nat.add_0_r. exact Y.
  - discriminate.
  - intros p m i j b x Es Eu [(b' & x' & Hi)|(g0 & Q & _)]; [|discriminate Q]. apply (S10 p m i j b x Es Eu). destruct (Nat.lt_ge_cases p (length (r_l T Front))) as [L|L].
    + rewrite nth_error_app1 in Hi by exact L. left. eauto.
    + rewrite nth_error_app2 in Hi by exact L. destruct (p - length (r_l T Front)) as [|q] eqn:Q; [|destruct q; discriminate Hi]. injection Hi as E1 _ _. right. exists g. split; [exact G|]. split; [lia|exact E1].
Qed.
(** What was closed stays so; and nothing that was given up is closed later. *)
Record Close_on (f : bool) (T : tab) (f' : bool) (T' : tab) : Prop := mkCloseOn {
  cn_on : f = true -> forall g, r_go T = Some g -> (f' = true /\ exists g', r_go T' = Some g' /\ item_of g' = item_of g /\ go_nth g' = go_nth g) \/ nth_error (r_l T' Front) (go_nth g) = Some (item_of g);
  cn_up : f = false -> f' = true -> forall g, r_go T = Some g -> go_up g = false }.
Theorem on_close f T f' T' : Sound_t T -> Sound_t T' -> On T T' -> Close_on f T f' T' -> On (close f T) (close f' T').
Proof.
  intros So So' [O1 O2 O3 O4 O5 O6 O7 O8] [N1 N2].
  assert (E0 : forall T1 f1, a_us (close f1 T1) = a_us T1 /\ a_z (close f1 T1) = a_z T1 /\ a_n (close f1 T1) = a_n T1 /\ r_z (close f1 T1) = r_z T1 /\ r_shut (close f1 T1) = r_shut T1 /\ t_fw (close f1 T1) = t_fw T1 /\ t_src (close f1 T1) = t_src T1 /\ r_l (close f1 T1) Back = r_l T1 Back)
    by (intros T1 f1; unfold close; destruct f1, (r_go T1); repeat split).
  destruct (E0 T f) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8), (E0 T' f') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8). clear E0.
  assert (Lb : forall f1 T1, exists y, r_l (close f1 T1) Front = r_l T1 Front ++ y) by (intros f1 T1; unfold close; destruct f1, (r_go T1); cbn; first [eexists; reflexivity|exists []; symmetry; apply app_nil_r]).
  constructor; rewrite ?X1, ?X2, ?X3, ?X4, ?X5, ?X6, ?X7, ?Y1, ?Y2, ?Y3, ?Y4, ?Y5, ?Y6, ?Y7; auto.
  - intros [|]; [|rewrite X8, Y8; exact (O4 Back)]. destruct (O4 Front) as (y & Ey), (Lb f' T') as (y' & Ey'). rewrite Ey'. unfold close at 1. destruct f; [|rewrite Ey, <- app_assoc; eauto]. destruct (r_go T) as [g|] eqn:G; [|rewrite Ey, <- app_assoc; eauto]. cbn [r_l].
    destruct (so_go _ So g G) as (G1 & _). destruct (N1 eq_refl g eq_refl) as [(-> & g' & G' & Ei & En)|Ex].
    + destruct (so_go _ So' g' G') as (G1' & _). assert (y = []) as -> by (rewrite Ey, length_app in G1'; destruct y; [reflexivity|cbn in G1'; lia]). rewrite app_nil_r in Ey. exists []. rewrite app_nil_r, <- Ey'. unfold close. rewrite G'. cbn [r_l]. rewrite Ei, Ey. reflexivity.
    + rewrite Ey, nth_error_app2 in Ex by lia. rewrite G1, Nat.sub_diag in Ex. destruct y as [|y0 y]; [discriminate Ex|]. injection Ex as ->. exists (y ++ y'). rewrite Ey, <- !app_assoc. reflexivity.
  - intros g G. unfold close in G. destruct f; [destruct (r_go T) as [g0|] eqn:G0; [discriminate G|rewrite G0 in G; discriminate G]|].
    destruct (O6 g G) as [(g' & G' & E1 & E2 & E3 & E4 & Ln & U)|(U & x & Ex & Lx)].
    + unfold close. rewrite G'. destruct f'; [|left; exists g'; rewrite G'; auto 10]. right. split; [exact (N2 eq_refl eq_refl g G)|]. cbn [r_l]. exists (go_text g'). split; [|exact Ln].
      destruct (so_go _ So' g' G') as (G1' & _). rewrite <- E1, G1', nth_error_app2, Nat.sub_diag by apply le_n. unfold item_of. rewrite E2, E4. reflexivity.
    + right. split; [exact U|]. exists x. split; [|exact Lx]. destruct (Lb f' T') as (y' & ->). exact (nth_more _ _ _ _ Ex).
Qed.
Theorem sound_close_w f T w : Sound_w T w -> Sound_w (close f T) w.
Proof. intros [S1 S2 S3]. constructor; [rewrite close_trim; apply sound_close, S1|rewrite close_c, close_z; exact S2|]. intros c. specialize (S3 c). unfold base in *. rewrite close_z, close_us. exact S3. Qed.
Theorem on_close_w f T w f' T' w' : Sound_w T w -> Sound_w T' w' -> On_w T w T' w' -> Close_on f T f' T' -> On_w (close f T) w (close f' T') w'.
Proof. intros S S' [O1 O2 O3] N. constructor; [rewrite !close_trim; apply on_close; [apply sw_t in S; exact S|apply sw_t in S'; exact S'|exact O1|destruct N; split; assumption]|rewrite !close_z; exact O2|rewrite !close_us; exact O3]. Qed.

(** ** Read whole *)
Local Abbreviation rspF := ((Front, ToClient) : conn * dir).
Section OF.
Variables (G : nat -> gfact -> Prop) (M : nat).
Variables (Pt : nat -> conn -> dir -> nat -> nat -> nat -> Prop) (Ab : nat -> conn -> Prop).
(** The client has read the response to its request [i], from [a] to [z], to
    its end; [f]: it was a final one. *)
Variable Wh : nat -> nat -> nat -> nat -> bool -> Prop.
Hypothesis L : Laid_g G M.
Hypothesis Ask : forall k c i a z, Pt k c ToServer i a z -> exists m b s, Ask_ G k c i a m b /\ old G k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Hypothesis Rsp : forall k c i a z, Pt k c ToClient i a z -> exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Hypothesis Stop : forall k k' c z z', Ab k c -> old G k (FSent c ToServer z) -> old G k' (FSent c ToServer z') -> length z' <= length z.
Hypothesis Whl : forall k i a z f, Wh k i a z f -> exists p t s, old G k (FGave Front p i a t f) /\ old G k (FSent Front ToClient s) /\ z = a + length t /\ z <= length s.
(** Its octets are a part too, of which each is used. *)
Definition Pt_w (k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := Pt k c w i a z \/ (c = Front /\ w = ToClient) /\ exists f, Wh k i a z f.
Inductive Did_w : TRDesync.deed (conn * dir) -> Prop :=
| DW_g d : Did_g G Pt Ab d -> Did_w d
| DW_got k i a z f : Wh k i a z f -> Did_w (TRDesync.Got rspF a z true)
| DW_used k i a z f x : Wh k i a z f -> a <= x < z -> Did_w (TRDesync.Used (rspF, x) (who Front i))
| DW_then k i a z f : Wh k i a z f -> Did_w (TRDesync.Then_ true (rspF, a) (if f then TRDesync.Ends_ else TRDesync.Goes_on)).
Definition Took_w (l : conn * dir) (x : nat) (n : xid) : Prop := Took_g G Pt l x n \/ l = rspF /\ exists k i a z f, Wh k i a z f /\ a <= x < z /\ n = who Front i.
Definition Unsent_w (l : conn * dir) (x : nat) : Prop := TRHistMade.Nowhere Did_w l x.
Local Abbreviation E0 := (Did_g G Pt_w Ab).

Lemma whole_part k c i a z : Pt_w k c ToClient i a z -> exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros [P|((-> & _) & f & W)]; [exact (Rsp _ _ _ _ _ P)|]. destruct (Whl _ _ _ _ _ W) as (p & t & s & Gv & S & -> & Ls). exists s. split; [exact S|]. destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Gv Gv) as (N & _). split; [lia|]. left. exists p, t, f. auto.
Qed.
Lemma base_free : ~ TRUnits.Desync_u E0 (Took_g G Pt_w) (Unsent_g G Pt_w Ab).
Proof.
  apply (no_desync_g G M Pt_w Ab L); [|exact whole_part|exact Stop]. intros k c i a z [P|((_ & X) & _)]; [exact (Ask _ _ _ _ _ P)|discriminate X].
Qed.
(** Each of the new deeds is among those, but for the word "whole" and for how
    the reader went on. *)
Lemma w_less d : Did_w d -> E0 d \/ (exists k i a z f, Wh k i a z f /\ (d = TRDesync.Got rspF a z true /\ E0 (TRDesync.Got rspF a z false) \/ d = TRDesync.Then_ true (rspF, a) (if f then TRDesync.Ends_ else TRDesync.Goes_on))).
Proof.
  intros [d0 D|k i a z f W|k i a z f x W R|k i a z f W].
  - left. revert D. apply did_g_more; auto. intros. left. assumption.
  - right. exists k, i, a, z, f. split; [exact W|]. left. split; [reflexivity|]. apply DG_old, DA_did. apply (DH_got _ _ k Front ToClient i a z). right. eauto.
  - left. apply DG_old, DA_did. eapply (DH_used _ _ k Front i a z); [right; eauto|exact R].
  - right. exists k, i, a, z, f. auto.
Qed.
Lemma w_same d : Did_w d -> (forall l a z, d <> TRDesync.Got l a z true) -> (forall m x, d <> TRDesync.Then_ true m x) -> E0 d.
Proof. intros D N N'. destruct (w_less d D) as [X|(k & i & a & z & f & _ & [(X & _)| X])]; [exact X|destruct (N _ _ _ X)|destruct (N' _ _ X)]. Qed.
(** Where it is put, it is put to that end, or so far; and never given up. *)
Lemma put_there k i a z f : Wh k i a z f -> forall z' e, E0 (TRDesync.Put rspF a z' e) -> a < z' -> z' <= z /\ e <> TRDesync.Cut.
Proof.
  intros W z' e D La. destruct (Whl _ _ _ _ _ W) as (p & t & s & Gv & S & -> & Ls). inversion D as [d0 D1 Q| | |]; subst. inversion D1 as [d1 D2 Q|]; subst. inversion D2 as [d2 D3 Q| |]; subst.
  inversion D3 as [| | |k1 c p1 i1 a1 t1 fin1 z1 G1 S1 L1|k1 c p1 i1 a1 t1 fin1 z1 G1 S1 Sh L1 L2|k1 g z1 G1 S1 L1| | | | | | | | | | | | |]; subst.
  - destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Gv G1) as (N & [(_ & _ & _ & <- & _)|O]); [|unfold Order in O; lia]. split; [lia|]. unfold done_of. destruct (_ <=? _); discriminate.
  - destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Gv G1) as (N & [(_ & _ & _ & <- & _)|O]); [|unfold Order in O; lia]. exfalso. pose proof (lg_shut _ _ L _ _ _ _ _ Sh S1 S). lia.
  - destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Gv Gv) as (N0 & _). destruct (lg_way _ _ L _ _ _ _ _ _ _ _ G1 Gv) as (N & [(_ & _ & _ & _ & Lt & Up)|O]); [|unfold Order in O; lia]. rewrite Up. split; [lia|discriminate].
Qed.
Lemma then_there k i a z f : Wh k i a z f -> forall x, E0 (TRDesync.Then_ false (rspF, a) x) -> x = if f then TRDesync.Ends_ else TRDesync.Goes_on.
Proof.
  intros W x D. destruct (Whl _ _ _ _ _ W) as (p & t & s & Gv & S & -> & Ls). inversion D as [d0 D1 Q| | |]; subst. inversion D1 as [d1 D2 Q|]; subst. inversion D2 as [d2 D3 Q| |]; subst.
  destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Gv Gv) as (N & _).
  inversion D3; subst;
    match goal with H : old G _ (FGave Front _ _ _ _ _) |- _ => destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ H H) as (N' & _); destruct (lg_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Gv H) as (_ & [(_ & _ & _ & _ & ->)|O]); [reflexivity|unfold Order in O; lia] end.
Qed.
Lemma put_old l a z e : E0 (TRDesync.Put l a z e) -> Did_g G Pt Ab (TRDesync.Put l a z e).
Proof.
  intros D. inversion D as [d0 D1 Q|k c i a0 m u z0 U Z| |]; subst; [|eapply DG_put; eassumption]. inversion D1 as [d1 D2 Q|c i a0 e0 U]; subst; [|apply DG_old; eapply DA_up; exact U]. inversion D2 as [d2 D3 Q| |]; subst. apply DG_old, DA_did, DH_did. exact D3.
Qed.
Theorem no_desync_w : ~ TRUnits.Desync_u Did_w Took_w Unsent_w.
Proof.
  intros D. pose proof base_free as Bf. rewrite TRUnits.desync_u_is in Bf. apply TRUnits.desync_u_is in D. destruct D as [D|(l & x & n & T & U)].
  2: { apply Bf. right. exists l, x, n. split.
    - destruct T as [T|(-> & k & i & a & z & f & W & R & ->)]; [|eapply TH_half; [right; eauto|exact R]]. destruct T as [l0 x0 n0 T|k c w i a z x0 P R]; [apply TH_took; exact T|eapply TH_half; [left; exact P|exact R]].
    - intros a z e X R. apply (U a z e); [|exact R]. apply DW_g, put_old, X. }
  assert (Dn : ~ TRDesync.Desync E0) by (intros X; apply Bf; left; exact X). clear Bf.
  assert (Sm : forall d, Did_w d -> match d with TRDesync.Got _ _ _ true => False | TRDesync.Then_ true _ _ => False | _ => True end -> E0 d) by (intros d X N; apply w_same; [exact X| |]; intros; intros ->; exact N).
  assert (Gt : forall l a z v, Did_w (TRDesync.Got l a z v) -> exists v', E0 (TRDesync.Got l a z v')).
  { intros l a z v X. destruct (w_less _ X) as [Y|(k & i & a0 & z0 & f & _ & [(Q & Y)|Q])]; [eauto| |discriminate Q]. injection Q as -> -> -> ->. eauto. }
  destruct D as [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v A B R|l a z e a' z' v A B R R'|l a z e z' A B R|l a z z' v A B R|l a z z' A B R]; apply Sm in A; try exact I.
    + destruct (Gt _ _ _ _ B) as (v' & B'). apply Dn. left. eapply TRDesync.DM_inside; eassumption.
    + destruct (Gt _ _ _ _ B) as (v' & B'). apply Dn. left. eapply TRDesync.DM_across; eassumption.
    + destruct (w_less _ B) as [Y|(k & i & a0 & z0 & f & W & [(Q & Y)|Q])]; [apply Dn; left; eapply TRDesync.DM_short; eassumption| |discriminate Q]. injection Q as -> -> ->.
      destruct (Whl _ _ _ _ _ W) as (p & t & s & Gv & _ & Ez & _). destruct (put_there _ _ _ _ _ W _ _ A ltac:(lia)). lia.
    + destruct (Gt _ _ _ _ B) as (v' & B'). apply Dn. left. eapply TRDesync.DM_long; eassumption.
    + destruct (w_less _ B) as [Y|(k & i & a0 & z0 & f & W & [(Q & Y)|Q])]; [apply Dn; left; eapply TRDesync.DM_cut; eassumption| |discriminate Q]. injection Q as -> -> ->. exact (proj2 (put_there _ _ _ _ _ W _ _ A R) eq_refl).
  - destruct D as (l & a & z & e & p & q & n & n' & A & B & C & F & X & N). apply Sm in A, C, F, X; try exact I. apply Dn. right. left. exists l, a, z, e, p, q, n, n'. auto 8.
  - apply Dn. right. right. left. destruct D as [m q n n' A B C N|l a z e p n A R B C|m r q q' q0 A B C N|m r q q' A B C|m r q A B].
    + apply Sm in A, B, C; try exact I. eapply TRDesync.DA_other; eassumption.
    + apply Sm in A, B, C; try exact I. eapply TRDesync.DA_none; eassumption.
    + apply Sm in A, B, C; try exact I. eapply TRDesync.DA_passed; eassumption.
    + apply Sm in A, B, C; try exact I. eapply TRDesync.DA_own; eassumption.
    + apply Sm in A, B; try exact I. eapply TRDesync.DA_passed_none; eassumption.
  - destruct D as (m & x & y & A & B & N). apply Sm in A; [|exact I]. destruct (w_less _ B) as [Y|(k & i & a0 & z0 & f & W & [(Q & Y)|Q])]; [apply Dn; right; right; right; exists m, x, y; auto|discriminate Q|].
    injection Q as -> ->. exact (N (then_there _ _ _ _ _ W _ A)).
Qed.
End OF.
