(** * FS-S12: SD 2.2 with many clients (DELTA-O66-A)

    [TRMany] has any number of clients, all on the same connections
    upstream, for SD 2.1.  Here the same is done for SD 2.2, and no
    definition is changed: [FSFinal] and [FSTake] are of any two kinds of
    connection, and the clients together are one more kind ([TRMany.many]).
    The request [i] of client [k] is [code k i].  What is read off is read
    off each client's connection by itself, as in SD 2.2 ([sidesF]).

    - [manyF_lawful], [manyF_wider]: what [FSFinal] asks of it.  So
      [finalg_exact], [finalg_stays], [finalg_source] and all of [FSTake]
      hold of many clients: [many22_exact], [many22_stays], [many22_source];
    - [many22_is]: a desync is one on the connection of a client, or on one
      upstream, or a taking from what was sent for another request, be it of
      the same client or not, or [Early];
    - [early_views]: an answer was passed on too soon exactly where some
      client sees it so, and [many22_views]: there is a desync exactly where
      there is one of SD 2.2 in some client's [TRMany.view].  In a view a
      request upstream for another client counts as the intermediary's own;
      it is still there, with its response;
    - [alone22_same], [alone22_all]: with one client, the verdict of SD 2.2,
      and every execution of SD 2.2 is had so;
    - [Part], [Mine22], [registers_view]: where a program with many clients is as
      [FSTake.Registers22] asks, so is what it does for each client.
      [registers_safe], [registers_source]: what follows of the program.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinkReal TRMany FSJoin FSFinal FSTake.
Import ListNotations.
Set Default Goal Selector "!".

Section Many.
Variables (a b : engine) (sa : list (g_ev a) -> side (g_L a) (g_X a)) (sb : list (g_ev b) -> side (g_L b) (g_X b)).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Hypothesis La' : Lawful (with_side a sa).
Hypothesis Lb' : Lawful (with_side b sb).
Hypothesis Wa : Wider a sa.
Hypothesis Wb : Wider b sb.
Hypothesis St : Steady a.
Local Abbreviation m := (many a).
Definition sidesF (t : list (g_ev m)) : side (g_L m) (g_X m) := sides (fun k => sa (at_c k t)).
Theorem manyF_lawful : Lawful (with_side m sidesF).
Proof. exact (many_lawful (with_side a sa) La' St). Qed.
Lemma few_all {A} (P : nat -> A -> Prop) (ks : list nat) : (forall k, exists l, forall x, P k x -> In x l) -> exists l, forall k x, In k ks -> P k x -> In (k, x) l.
Proof.
  intros H. induction ks as [|k ks (l & IH)]; [exists []; intros ? ? []|]. destruct (H k) as (l0 & H0). exists (map (pair k) l0 ++ l). intros k' x [<-|I] Px; apply in_or_app; [left; apply in_map; auto|right; auto].
Qed.
Theorem manyF_wider : Wider m sidesF.
Proof.
  constructor; cbn [many g_ev g_L g_X g_run g_side]; unfold sidesF.
  - intros t q j (k & q0 & i & -> & -> & D)%d_asked. apply d_asked. exists k, q0, i. repeat split. exact (wd_asked _ _ Wa _ _ _ D).
  - intros t x p q (q0 & -> & F). exists q0. split; [reflexivity|exact (wd_for _ _ Wa _ _ _ _ F)].
  - intros t x p. exact (wd_none _ _ Wa _ _ _).
  - intros t x p n. split; intros (i & -> & T); exists i; (split; [reflexivity|]); now apply (wd_takes _ _ Wa).
  - intros t x p R M. apply made_all. apply made_all in M. exact (wd_made _ _ Wa _ _ _ (R _) M).
  - intros t x p R M. apply made_all. apply made_all in M. exact (wd_back _ _ Wa _ _ _ (R _) M).
  - intros t R. destruct (few_all (fun k z => Is_made (g_side a (at_c k t)) (fst z) (snd z)) (map fst t)) as (l & H).
    { intros k. destruct (wd_few _ _ Wa _ (R k)) as (l & H). exists l. intros [x p]. apply H. }
    exists (map (fun z => ((fst z, fst (snd z)), snd (snd z))) l). intros [k x] p M. apply made_all in M. cbn [fst snd] in M. apply in_map_iff. exists (k, (x, p)). split; [reflexivity|]. apply H; [|exact M].
    destruct (in_dec Nat.eq_dec k (map fst t)) as [I|N]; [exact I|exfalso]. apply (g_unmade_yet _ La x p). assert (E : at_c k t = []); [|rewrite <- E; exact M].
    clear - N. induction t as [|[k' e] t IH]; [reflexivity|]. cbn in *. destruct (Nat.eqb_spec k' k) as [->|]; [tauto|]. apply IH. tauto.
Qed.

Local Abbreviation MRun := (JRun m b).
Local Abbreviation mev := (jev m b).
Local Abbreviation D := (fun t k => sa (at_c k (dn m b t))).
Local Abbreviation U := (fun t c => sb (ups m b c t)).
Local Abbreviation Lm := (many_lawful a La St).
(** ** The verdict *)
Definition Many_desync : list mev -> Prop := FL_desync m b sidesF sb.
Definition Many_facts := FL_facts m b sidesF sb.
Definition Many_early : list mev -> nat -> nat -> Prop := Early m b sidesF sb.
Theorem many22_exact t : MRun t -> Goods m b t -> (Core (Many_facts t) <-> ~ Many_desync t).
Proof. exact (finalg_exact _ _ _ _ Lm Lb manyF_lawful Lb' manyF_wider t). Qed.
Theorem many22_stays t t' : MRun (t ++ t') -> Goods m b (t ++ t') -> Many_desync t -> Many_desync (t ++ t').
Proof. exact (finalg_stays _ _ _ _ Lm Lb manyF_lawful Lb' manyF_wider t t'). Qed.
(** What was made for request [i] of client [k] was taken from what is for
    something else. *)
Definition Crosswise22 (t : list mev) : Prop := exists k x p q i c y p', s_for (D t k) x p q /\ s_deeds (D t k) (Asked q i) /\ drew_ m b t (k, x) p c y p' /\
  (s_none (U t c) y p' \/ exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ (Sent_own a b t c j \/ exists k' i', Sent_for a b t c j k' i' /\ (k', i') <> (k, i))).
Lemma crosswise22_is t : FL_mis0 m b sidesF sb t <-> Crosswise22 t.
Proof.
  split.
  - intros ([k x] & p & q & n & c & y & p' & (q0 & -> & F) & A & Dr & H). cbn in F, A. apply d_asked_on in A as (i & -> & A). exists k, x, p, q0, i, c, y, p'. repeat (split; [assumption|]). destruct H as [N|(q' & j & o & F' & A' & S & Ne)]; [now left|right]. exists q', j. split; [exact F'|]. split; [exact A'|].
    destruct o as [|n]; [now left|right]. exists (fst (who n)), (snd (who n)). unfold Sent_for. rewrite code_who. split; [exact S|]. intros [= E1 E2]. apply Ne. rewrite <- (code_who n). now rewrite E1, E2.
  - intros (k & x & p & q & i & c & y & p' & F & A & Dr & H). exists (k, x), p, (on k q), (code k i), c, y, p'. split; [now exists q|]. split; [apply d_asked_on; eauto|]. split; [exact Dr|]. destruct H as [N|(q' & j & F' & A' & S)]; [now left|right].
    destruct S as [S|(k' & i' & S & Ne)]; [exists q', j, ProxyOwn|exists q', j, (ClientRequest (code k' i'))]; repeat (split; [assumption|]); [discriminate|]. intros [= [-> ->]%code_one]. now apply Ne.
Qed.
Section Of.
Variable t : list mev.
Hypothesis R : MRun t.
Hypothesis G : Goods m b t.
Lemma fairF_k k : Fair (D t k). Proof. exact (g_fair _ La' _ (jrun_dn _ _ Lm t R k) (proj1 G k)). Qed.
Theorem many22_is : Many_desync t <-> (exists k, Desync_on (D t k)) \/ (exists c, Desync_on (U t c)) \/ Crosswise22 t \/ exists c j, Many_early t c j.
Proof. unfold Many_desync. rewrite (finalg_is _ _ _ _ Lm Lb manyF_lawful Lb' manyF_wider _ R G), crosswise22_is. unfold sidesF. now rewrite (on_all _ fairF_k). Qed.
(** Every octet that client [k] uses for its request [i] comes from octets
    made for a request, begun by then, that was sent for that one. *)
Theorem many22_source k x p i : On_record m b t -> ~ Many_desync t -> s_takes (D t k) x p i -> exists l, Rec_of m b t (k, x) p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ Is_asked (g_side b (ups m b c t)) j /\ Sent_for a b t c j k i.
Proof. intros O N T. apply (finalg_source _ _ _ _ Lm Lb manyF_lawful Lb' manyF_wider t (k, x) p (code k i) R G O N). now exists i. Qed.
End Of.

(** ** As one client is concerned *)
Local Abbreviation vw := (view a b).
Local Abbreviation V1 := (FL_desync a b sa sb).
Theorem early_views t c j : Many_early t c j <-> exists k, Early a b sa sb (vw k t) c j.
Proof.
  split.
  - intros (t1 & [k0 e] & ds & t2 & -> & [k x] & p & l0 & y & p' & q' & [M N] & (q & q0 & -> & F) & El & I & F' & A & Na). cbn [fst snd] in F. apply made_all in M. cbn [fst snd] in M. rewrite at_appm in M, F.
    assert (N' : ~ Is_made (g_side a (at_c k (dn m b t1))) x p) by (intros X; apply N, made_all; exact X). destruct (Nat.eq_dec k0 k) as [->|Ne]; [|rewrite (at_otherm _ _ _ _ Ne), app_nil_r in M; destruct (N' M)]. rewrite at_onem in M, F.
    exists k, (vw k t1), e, (fun x p => ds (k, x) p), (vw k t2). split; [rewrite view_app; change (JDn m b (k, e) ds :: t2) with ([JDn m b (k, e) ds] ++ t2); rewrite view_app; cbn; now rewrite Nat.eqb_refl|].
    exists x, p, l0, y, p', q'. rewrite view_dn, view_up. split; [split; assumption|]. split; [now exists q0|]. auto.
  - intros (k & t1' & e & ds & t2' & E & x & p & l0 & y & p' & q' & [M N] & (q & F) & El & I & F' & A & Na). apply view_split in E as (t1 & f & t2 & -> & -> & V). destruct f as [[k' f] ds'|c' f o]; [|discriminate V]. cbn in V. destruct (Nat.eqb_spec k' k) as [->|]; [|discriminate V]. injection V as <- <-.
    rewrite view_dn in M, N, F. rewrite view_up in F', A, Na. exists t1, (k, f), ds', t2. split; [reflexivity|]. exists (k, x), p, l0, y, p', q'.
    split; [split; [apply made_all; cbn [fst snd]; rewrite at_appm, at_onem; exact M|intros X; apply made_all in X; exact (N X)]|]. split; [exists (on k q), q; split; [reflexivity|]; cbn [fst snd]; rewrite at_appm, at_onem; exact F|]. auto.
Qed.
Lemma mis_views t : Crosswise22 t <-> exists k, FL_mis0 a b sa sb (vw k t).
Proof.
  split.
  - intros (k & x & p & q & i & c & y & p' & F & A & Dr & H). exists k, x, p, q, i, c, y, p'. rewrite view_dn, view_up, view_drew. repeat (split; [assumption|]). destruct H as [N|(q' & j & F' & A' & S)]; [now left|right].
    assert (Q : exists r, Sent_as m b t c j (Some r) /\ r <> ClientRequest (code k i)) by (destruct S as [S|(k' & i' & S & Ne)]; [exists ProxyOwn; split; [exact S|discriminate]|exists (ClientRequest (code k' i')); split; [exact S|intros [= [-> ->]%code_one]; now apply Ne]]).
    destruct Q as (r & Sr & Nr). assert (Z : exists o, mine k (Some r) = Some o) by (destruct r as [|n]; cbn; [eauto|destruct (fst (who n) =? k); eauto]). destruct Z as (o & Eo). exists q', j, o. repeat (split; [assumption|]). split; [apply view_sent; exists (Some r); auto|]. intros ->. apply mine_req in Eo. injection Eo as ->. now apply Nr.
  - intros (k & x & p & q & i & c & y & p' & F & A & Dr & H). rewrite view_dn in F, A. rewrite view_up in H. apply view_drew in Dr. exists k, x, p, q, i, c, y, p'. repeat (split; [assumption|]). destruct H as [N|(q' & j & o & F' & A' & S & Ne)]; [now left|right]. exists q', j. repeat (split; [assumption|]).
    apply view_sent in S as (r0 & S & E). destruct r0 as [[|n]|]; [now left| |discriminate E]. right. exists (fst (who n)), (snd (who n)). unfold Sent_for. rewrite code_who. split; [exact S|]. intros [= E1 E2]. apply Ne. cbn in E. rewrite E1, Nat.eqb_refl, E2 in E. now injection E.
Qed.
Section Views.
Variable t : list mev.
Hypothesis R : MRun t.
Hypothesis G : Goods m b t.
Local Abbreviation Rv k := (view_run a b k t R).
Local Abbreviation Gv k := (view_good a b k t G).
Lemma view22_is k : V1 (vw k t) <-> Desync_on (D t k) \/ (exists c, Desync_on (U t c)) \/ FL_mis0 a b sa sb (vw k t) \/ exists c j, Early a b sa sb (vw k t) c j.
Proof.
  rewrite (finalg_is _ _ _ _ La Lb La' Lb' Wa _ (Rv k) (Gv k)), view_dn. assert (Q : (exists c, Desync_on (sb (ups a b c (vw k t)))) <-> exists c, Desync_on (U t c)); [|tauto].
  split; intros (c & X); exists c; [rewrite view_up in X; exact X|rewrite view_up; exact X].
Qed.
Theorem many22_views : Many_desync t <-> exists k, V1 (vw k t).
Proof.
  rewrite (many22_is _ R G), mis_views. split.
  - intros [(k & X)|[X|[(k & X)|(c & j & X)]]]; [exists k|exists 0|exists k|apply early_views in X as (k & X); exists k]; apply view22_is; eauto 7.
  - intros (k & X). apply view22_is in X as [X|[X|[X|(c & j & X)]]]; [left; eauto|auto|right; right; left; eauto|]. right. right. right. exists c, j. apply early_views. eauto.
Qed.
Corollary many22_core : Core (Many_facts t) <-> forall k, Core (FL_facts a b sa sb (vw k t)).
Proof.
  rewrite (many22_exact _ R G), many22_views. split; [intros N k; apply (finalg_exact _ _ _ _ La Lb La' Lb' Wa _ (Rv k) (Gv k)); eauto|intros C (k & X); exact (proj1 (finalg_exact _ _ _ _ La Lb La' Lb' Wa _ (Rv k) (Gv k)) (C k) X)].
Qed.
(** *** One client only *)
Theorem alone22_same k : Alone a b t k -> (Many_desync t <-> V1 (vw k t)).
Proof.
  intros Al. rewrite many22_views. split; [|eauto]. intros (k' & X). destruct (Nat.eq_dec k' k) as [->|N]; [exact X|]. apply view22_is. apply view22_is in X as [X|[X|[(x & p & q & i & c & y & p' & F & _)|(c & j & t1 & e & ds & t2 & E & _)]]]; [left|auto|exfalso|exfalso].
  - pose proof (fairF_k _ R G k') as F0. pose proof (fairF_k _ R G k) as Fk. cbn beta in X, F0. rewrite (Al _ N) in X, F0. pose proof (jrun_dn _ _ Lm _ R k) as Rk. pose proof (proj1 G k) as Gk. cbn [many g_run g_good] in Rk, Gk.
    exact (side_stays _ _ (g_grows _ La' [] _ Rk) F0 Fk (g_desync_stays _ La' [] _ Rk Gk) X).
  - rewrite view_dn, (Al _ N) in F. apply (g_unmade_yet _ La' x p). left. eauto.
  - apply (f_equal (dn a b)) in E. rewrite view_dn, (Al _ N), dn_app in E. destruct (dn a b t1); discriminate E.
Qed.
End Views.
Lemma same_early t t' c j : Same a b t t' -> Early a b sa sb t c j -> Early a b sa sb t' c j.
Proof.
  intros S (t1 & e & ds & t2 & -> & x & p & l0 & y & p' & q' & M & F & El & I & F' & A & N). apply Forall2_app_inv_l in S as (t1' & w & S1 & S2 & ->). inversion S2 as [|? f ? t2' H S3]; subst. destruct f as [f ds'|]; [|destruct H]. destruct H as [<- H].
  destruct (same_ends _ _ _ _ S1) as [Ed Eu]. exists t1', e, ds', t2'. split; [reflexivity|]. exists x, p, l0, y, p', q'. rewrite <- Ed, <- Eu, <- H. auto 8.
Qed.
Lemma same22 t t' : JRun a b t -> Goods a b t -> JRun a b t' -> Same a b t t' -> V1 t -> V1 t'.
Proof.
  intros R G R' S X. destruct (same_ends _ _ _ _ S) as [Ed Eu]. assert (G' : Goods a b t') by (destruct G as [G1 G2]; split; [now rewrite <- Ed|intros c; now rewrite <- Eu]).
  apply (finalg_is _ _ _ _ La Lb La' Lb' Wa _ R' G'). apply (finalg_is _ _ _ _ La Lb La' Lb' Wa _ R G) in X. rewrite Ed in X. destruct X as [X|[(c & X)|[(x & p & q & i & c & y & p' & F & A & (l & Dr & I) & H)|(c & j & X)]]]; [auto|right; left; exists c; now rewrite <- Eu| |right; right; right; exists c, j; exact (same_early _ _ _ _ S X)].
  right. right. left. rewrite Ed in F, A. exists x, p, q, i, c, y, p'. rewrite <- Eu. repeat (split; [assumption|]). split; [exists l; split; [exact (same_rec _ _ _ _ _ _ _ S Dr)|exact I]|]. destruct H as [N|(q' & j & o & F' & A' & Sn & Ne)]; [now left|right]. exists q', j, o. repeat (split; [assumption|]). split; [exact (same_sent _ _ _ _ _ _ _ S Sn)|exact Ne].
Qed.
(** Every execution of SD 2.2 is one of these, with the same verdict. *)
Theorem alone22_all k t : JRun a b t -> Goods a b t -> let t' := lift a b k t in MRun t' /\ Goods m b t' /\ Alone a b t' k /\ at_c k (dn m b t') = dn a b t /\ (forall c, ups m b c t' = ups a b c t) /\ (Many_desync t' <-> V1 t).
Proof.
  intros R G. cbn zeta. destruct (alone_all a La St b Lb k t R) as (M & Al & Ed & Eu & Q). destruct (Q G) as (G' & _). repeat (split; [assumption|]). rewrite (alone22_same _ M G' k Al).
  pose proof (view_run a b k _ M) as Rv. pose proof (view_good a b k _ G') as Gv. split; [exact (same22 _ _ Rv Gv R (lift_same a b k t))|exact (same22 _ _ R G Rv (same_back _ _ _ _ (lift_same a b k t)))].
Qed.

(** ** The program beside the record *)
(** The part of client [k] in what a program has of all its clients. *)
Definition Part (k : nat) (s : side (nat * g_L a) (nat * g_X a)) : side (g_L a) (g_X a) := Side _ _
  (fun f => match f with Says c => s_facts s (Says (tag_claim k c)) | Exits q o => s_facts s (Exits (on k q) o) | _ => False end)
  (fun d => s_deeds s (tag_deed k d)) (fun x p i => s_takes s (k, x) p (code k i)) (fun x p q => s_for s (k, x) p (on k q)) (fun x p => s_none s (k, x) p)
  (fun l p i => s_took s (k, l) p (code k i)) (fun l p => s_unsent s (k, l) p).
Lemma tag_claim_one {L} k (c : @claim nat L) k' (c' : @claim nat L) : tag_claim k c = tag_claim k' c' -> k = k' /\ c = c'.
Proof.
  destruct c as [w l f z x e], c' as [w' l' f' z' x' e']. unfold tag_claim. cbn. intros E. injection E as Ew -> -> -> -> -> ->. split; [reflexivity|]. f_equal. destruct w as [i|], w' as [i'|]; cbn in Ew; try discriminate; [|reflexivity]. injection Ew as Ew. now apply code_one in Ew as [_ ->].
Qed.
Lemma tag_deed_one {L} k (d : deed L) k' (d' : deed L) : tag_deed k d = tag_deed k' d' -> k = k' /\ d = d'.
Proof.
  destruct d, d'; unfold tag_deed; intros E; try discriminate E; inversion E; clear E;
    repeat match goal with H : on _ _ = on _ _ |- _ => apply on_one in H as [? ?] | H : code _ _ = code _ _ |- _ => apply code_one in H as [? ?] | q : (_ * nat)%type |- _ => destruct q | q : at_ |- _ => destruct q end; cbn [fst snd] in *; subst; auto.
Qed.
Lemma same_part k (s s' : side (nat * g_L a) (nat * g_X a)) : Same_side s s' -> Same_side (Part k s) (Part k s').
Proof. assert (K : forall s s', Within s s' -> Within (Part k s) (Part k s')) by (intros r r' []; constructor; cbn; auto; intros []; auto). intros [A B]. split; now apply K. Qed.
Lemma part_sides k (S : nat -> side (g_L a) (g_X a)) : Fair (S k) -> Same_side (Part k (sides S)) (S k).
Proof.
  intros F. split; constructor; cbn.
  - intros [c|? ?|? ?|?|?|q o] H; cbn in H; [|destruct H|destruct H|destruct H|destruct H|].
    + remember (Says (tag_claim k c)) as f eqn:Ef. destruct H as [k' c' A|k' q' o' A]; [|discriminate Ef]. assert (E : tag_claim k' c' = tag_claim k c) by congruence. apply tag_claim_one in E as [-> ->]. exact A.
    + remember (Exits (on k q) o) as f eqn:Ef. destruct H as [k' c' A|k' q' o' A]; [discriminate Ef|]. assert (E : on k' q' = on k q) by congruence. assert (Eo : o' = o) by congruence. apply on_one in E as [-> ->]. subst o'. exact A.
  - intros d H. inversion H as [k' d' A E]. apply tag_deed_one in E as [-> ->]. exact A.
  - intros x p n (i & E & T). apply code_one in E as [_ ->]. exact T.
  - intros x p q (q0 & E & T). apply on_one in E as [_ ->]. exact T.
  - auto.
  - intros l p n (i & E & T). apply code_one in E as [_ ->]. exact T.
  - auto.
  - intros f H. pose proof (f_in _ F _ H) as P. destruct f; try destruct P; now constructor.
  - intros d H. now constructor.
  - intros x p n T. now exists n.
  - intros x p q T. now exists q.
  - auto.
  - intros l p n T. now exists n.
  - auto.
Qed.
(** [So]: which requests upstream the program passed on too soon for this
    client, [O]: that some end is open as far as this client sees. *)
Definition Mine22 (k : nat) (r : real22 m b) (So : nat -> nat -> Prop) (O : Prop) : real22 a b :=
  Real22 _ _ (Real (Part k (r_dn r)) (r_up r) (fun c j o => exists o0, r_sent r c j o0 /\ mine k (Some o0) = Some o) (fun x p c y p' => r_took r (k, x) p c y p')) So O.
Lemma soon_view t k x p c y p' j : Soon_at m b sidesF sb t (k, x) p c y p' j <-> Soon_at a b sa sb (vw k t) x p c y p' j.
Proof.
  split.
  - intros (t1 & [k0 e] & ds & t2 & q' & -> & [M N] & (q & q0 & -> & F) & F' & A & Na). cbn [fst snd] in F. apply made_all in M. cbn [fst snd] in M. rewrite at_appm in M, F.
    assert (N' : ~ Is_made (g_side a (at_c k (dn m b t1))) x p) by (intros X; apply N, made_all; exact X). destruct (Nat.eq_dec k0 k) as [->|Ne]; [|rewrite (at_otherm _ _ _ _ Ne), app_nil_r in M; destruct (N' M)]. rewrite at_onem in M, F.
    exists (vw k t1), e, (fun x p => ds (k, x) p), (vw k t2), q'. split; [rewrite view_app; change (JDn m b (k, e) ds :: t2) with ([JDn m b (k, e) ds] ++ t2); rewrite view_app; cbn; now rewrite Nat.eqb_refl|].
    rewrite view_dn, view_up. split; [split; assumption|]. split; [now exists q0|]. auto.
  - intros (t1' & e & ds & t2' & q' & E & [M N] & (q & F) & F' & A & Na). apply view_split in E as (t1 & f & t2 & -> & -> & V). destruct f as [[k' f] ds'|c' f o]; [|discriminate V]. cbn in V. destruct (Nat.eqb_spec k' k) as [->|]; [|discriminate V]. injection V as <- <-.
    rewrite view_dn in M, N, F. rewrite view_up in F', A, Na. exists t1, (k, f), ds', t2, q'. split; [reflexivity|].
    split; [split; [apply made_all; cbn [fst snd]; rewrite at_appm, at_onem; exact M|intros X; apply made_all in X; exact (N X)]|]. split; [exists (on k q), q; split; [reflexivity|]; cbn [fst snd]; rewrite at_appm, at_onem; exact F|]. auto.
Qed.
Variables (OpM : list mev -> Prop) (Op1 : list (jev a b) -> Prop).
Section Program.
Variables (t : list mev) (r : real22 m b).
Hypothesis K : Registers22 m b sidesF sb OpM t r.
Hypothesis R : MRun t.
Hypothesis G : Goods m b t.
Theorem registers_view k So O : (forall c j, So c j <-> exists x p y p', r_took r (k, x) p c y p' /\ Soon_at m b sidesF sb t (k, x) p c y p' j) -> (O <-> Op1 (vw k t)) -> Registers22 a b sa sb Op1 (vw k t) (Mine22 k r So O).
Proof.
  intros HS HO. constructor; cbn [Mine22 r_real r_soon r_open r_dn r_up r_sent r_took].
  - rewrite view_dn. refine (same_trans _ _ _ (same_part k _ _ (r2_dn _ _ _ _ _ _ _ K)) _). exact (part_sides k (fun k => sa (at_c k (dn m b t))) (fairF_k _ R G k)).
  - intros c. rewrite view_up. exact (r2_up _ _ _ _ _ _ _ K c).
  - intros c j o. unfold snt_. rewrite view_sent. split.
    + intros (o0 & S & E). exists (Some o0). split; [now apply (r2_sent _ _ _ _ _ _ _ K)|now symmetry].
    + intros ([o0|] & S & E); [|discriminate E]. exists o0. split; [now apply (r2_sent _ _ _ _ _ _ _ K)|now symmetry].
  - exact (proj1 (many_recorded a b t) (r2_known _ _ _ _ _ _ _ K) k).
  - intros x p c y p' T. apply view_drew. exact (r2_took _ _ _ _ _ _ _ K _ _ _ _ _ T).
  - intros c j. rewrite HS. split; intros (x & p & y & p' & T & B); exists x, p, y, p'; (split; [exact T|now apply soon_view]).
  - exact HO.
Qed.
Theorem registers_safe : ~ Many_desync t /\ ~ OpM t -> ~ Real22_desync m b r /\ ~ r_open _ _ r.
Proof. exact (registered22_settled _ _ _ _ Lm Lb manyF_lawful Lb' manyF_wider OpM t r K R G). Qed.
(** What the program really took an octet from that client [k] uses for its
    request [i] was made for a request it had sent for that very one. *)
Theorem registers_source k x p i : ~ Many_desync t -> s_takes (Part k (r_dn r)) x p i -> forall c y p', r_took r (k, x) p c y p' ->
  exists q' j, s_for (r_up r c) y p' q' /\ s_deeds (r_up r c) (Asked q' j) /\ Is_asked (g_side b (ups m b c t)) j /\ r_sent r c j (ClientRequest (code k i)).
Proof. intros N T. exact (proj2 (registered22_source _ _ _ _ Lm Lb manyF_lawful Lb' manyF_wider OpM t r K R G (k, x) p (code k i) N T)). Qed.
End Program.
End Many.
