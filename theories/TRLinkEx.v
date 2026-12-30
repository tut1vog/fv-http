(** * SD-2.1-C (file TRLinkEx): witnesses for any two kinds of connection

    [Sample g]: one connection of the kind [g] with two requests on it, and
    what is made for them: both ends behave, every octet of a response is
    made for one of the two, and the client uses one octet for the request
    it was made for ([z_use0]) or for the other ([z_use1]).  In [z_lost]
    the same connection has a response made for none.

    [tale]: a client asks for two things on a connection as in the one
    sample; the intermediary sends both on each of two connections as in
    the other, on connection 1 with the two changed about; then it answers.
    The events on the connections are the same in all that follows, but for
    the one use at the end; what is on record of the sources is not.

    - [right_fine]: each octet from a response to its own request;
    - [wrong_seen]: each from one to the other, and [tail_seen]: but for one
      octet they are right.  No connection has a desync by itself;
    - [own_fine]: the intermediary made them all by itself;
    - [lost_seen]: taken from what is known to be made for no request;
    - [detour_seen]: taken from a response to the other request and used
      for that one.  What the client's request 1 gets was made for it, two
      errors having met, and it is a desync;
    - [unknown_quiet] (SD21-F02): [wrong_seen] with nothing on record.
      There is no desync then, and the record of [wrong_seen] is one that
      the very same connections allow: so without the records the absence of
      a desync does not say that the source is right. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink.
Import ListNotations.
Set Default Goal Selector "!".

Record Sample (g : engine) := {
  z_ask : list (g_ev g); z_say : list (g_ev g); z_lost : list (g_ev g); z_use0 : g_ev g; z_use1 : g_ev g;
  z_0 : nat; z_1 : nat; z_x : g_X g; z_p : nat; z_p' : nat; z_own : g_X g -> nat -> bool;
  z_run : forall u, u = z_use0 \/ u = z_use1 -> g_run g (z_ask ++ z_say ++ [u]) /\ g_good g (z_ask ++ z_say ++ [u]) /\ (forall x p q i, s_for (g_side g (z_ask ++ z_say ++ [u])) x p q -> s_deeds (g_side g (z_ask ++ z_say ++ [u])) (Asked q i) -> i = if z_own x p then z_0 else z_1)
    /\ (forall x p, ~ s_none (g_side g (z_ask ++ z_say ++ [u])) x p) /\ ~ Desync (s_deeds (g_side g (z_ask ++ z_say ++ [u]))) /\ ~ Loose_on (g_side g (z_ask ++ z_say ++ [u]));
  z_asked : Is_asked (g_side g z_ask) z_0 /\ Is_asked (g_side g z_ask) z_1 /\ z_0 <> z_1;
  z_unmade : forall x p, ~ Is_made (g_side g z_ask) x p;
  z_took : s_takes (g_side g (z_ask ++ z_say ++ [z_use0])) z_x z_p z_0 /\ s_takes (g_side g (z_ask ++ z_say ++ [z_use1])) z_x z_p z_1 /\ g_came g (z_ask ++ z_say ++ [z_use0]) z_x z_p;
  z_quiet : ~ Desync_on (g_side g (z_ask ++ z_say ++ [z_use0]));
  z_two : z_p <> z_p' /\ z_own z_x z_p = true /\ z_own z_x z_p' = true /\ forall u, u = z_use0 \/ u = z_use1 -> Is_made (g_side g (z_ask ++ z_say ++ [u])) z_x z_p /\ Is_made (g_side g (z_ask ++ z_say ++ [u])) z_x z_p';
  z_none : g_run g (z_ask ++ z_lost) /\ g_good g (z_ask ++ z_lost) /\ s_none (g_side g (z_ask ++ z_lost)) z_x z_p /\ g_came g (z_ask ++ z_lost) z_x z_p /\ ~ Desync_on (g_side g (z_ask ++ z_lost)) }.
Arguments z_ask {g}. Arguments z_say {g}. Arguments z_lost {g}. Arguments z_use0 {g}. Arguments z_use1 {g}. Arguments z_0 {g}. Arguments z_1 {g}. Arguments z_x {g}. Arguments z_p {g}. Arguments z_p' {g}. Arguments z_own {g}.

Section Any.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Variables (A : Sample a) (B : Sample b).
Hypothesis same_dec : forall x : g_X a, {x = z_x A} + {x <> z_x A}.
Local Abbreviation takings := (g_X a -> nat -> option (list (nat * (g_X b * nat)))).
Local Abbreviation jev := (jev a b).
Local Abbreviation JRun := (JRun a b).
Local Abbreviation dn := (dn a b).
Local Abbreviation ups := (ups a b).

(** ** One record for all of a connection *)
Definition dns (ds : takings) (w : list (g_ev a)) : list jev := map (fun e => JDn a b e ds) w.
Definition upsw (c : nat) (o : nat -> option (Origin nat)) (w : list (g_ev b)) : list jev := map (fun e => JUp a b c e o) w.
Lemma dns_is ds w : dn (dns ds w) = w /\ forall c, ups c (dns ds w) = [].
Proof. induction w as [|e w [X Y]]; [auto|]. split; [exact (f_equal (cons e) X)|exact Y]. Qed.
Lemma upsw_is c o w : dn (upsw c o w) = [] /\ forall c', ups c' (upsw c o w) = if c =? c' then w else [].
Proof. induction w as [|e w [X Y]]; [split; [reflexivity|intros c'; now destruct (c =? c')]|]. split; [exact X|]. intros c'. cbn. specialize (Y c'). unfold TRLink.ups, upsw in Y. rewrite Y. now destruct (c =? c'). Qed.
Lemma dns_run ds t w : JRun t -> g_run a (dn t ++ w) -> ((forall x p, ~ Is_made (g_side a (dn t ++ w)) x p) \/ forall x p l c y p', ds x p = Some l -> In (c, (y, p')) l -> g_came b (ups c t) y p') -> JRun (t ++ dns ds w).
Proof.
  intros R. induction w as [|e w IH] using rev_ind; intros S C; [cbn; now rewrite app_nil_r|]. unfold dns. rewrite map_app, app_assoc. rewrite app_assoc in S. pose proof (g_front _ La _ _ S) as S0. change (map _ w) with (dns ds w). destruct (dns_is ds w) as [X Y].
  apply JR_dn; [apply (IH S0)|rewrite dn_app, X; exact S|].
  - destruct C as [C|C]; [left; intros x p M; apply (C x p); rewrite app_assoc; exact (made_grows _ _ _ _ (g_grows _ La _ _ S) M)|now right].
  - rewrite dn_app, X. intros x p l c y p' [M _] E I. rewrite ups_app, Y, app_nil_r. destruct C as [C|C]; [destruct (C x p); now rewrite app_assoc|exact (C _ _ _ _ _ _ E I)].
Qed.
Lemma upsw_run c o t w : JRun t -> g_run b (ups c t ++ w) -> (forall j i, o j = Some (ClientRequest i) -> Is_asked (g_side a (dn t)) i) -> JRun (t ++ upsw c o w).
Proof.
  intros R. induction w as [|e w IH] using rev_ind; intros S C; [cbn; now rewrite app_nil_r|]. unfold upsw. rewrite map_app, app_assoc. rewrite app_assoc in S. change (map _ w) with (upsw c o w). destruct (upsw_is c o w) as [X Y].
  apply JR_up; [exact (IH (g_front _ Lb _ _ S) C)|rewrite ups_app, Y, Nat.eqb_refl; exact S|]. intros j i _ E. rewrite dn_app, X, app_nil_r. exact (C _ _ E).
Qed.
Definition All_by (ds : takings) (o : nat -> nat -> option (Origin nat)) (t : list jev) : Prop := forall e, In e t -> match e with JDn _ _ _ d => d = ds | JUp _ _ c _ o' => o' = o c end.
Lemma by_rec ds o t x p r : All_by ds o t -> Rec_of a b t x p r -> r = ds x p.
Proof. intros H (t1 & e & d & t2 & -> & _ & ->). specialize (H (JDn a b e d) ltac:(apply in_or_app; right; now left)). cbn in H. now subst d. Qed.
Lemma by_sent ds o t c j r : All_by ds o t -> Sent_as a b t c j r -> r = o c j.
Proof. intros H (t1 & e & d & t2 & -> & _ & ->). specialize (H (JUp a b c e d) ltac:(apply in_or_app; right; now left)). cbn in H. now subst d. Qed.

(** ** The tale *)
Definition orig (c j : nat) : option (Origin nat) := Some (ClientRequest (if Bool.eqb (c =? 0) (j =? z_0 B) then z_0 A else z_1 A)).
Lemma orig_of c j i : orig c j = Some (ClientRequest i) -> i = z_0 A \/ i = z_1 A.
Proof. unfold orig. intros [= <-]. destruct (Bool.eqb (c =? 0) (j =? z_0 B)); auto. Qed.
Definition whole {g} (S : Sample g) (u : g_ev g) := z_ask S ++ z_say S ++ [u].
Definition tale (ds : takings) (up0 : list (g_ev b)) (u : g_ev a) : list jev :=
  ((dns ds (z_ask A) ++ upsw 0 (orig 0) up0) ++ upsw 1 (orig 1) (whole B (z_use0 B))) ++ dns ds (z_say A ++ [u]).
Definition good_up (w : list (g_ev b)) : Prop := g_run b w /\ g_good b w /\ g_came b w (z_x B) (z_p B) /\ ~ Desync_on (g_side b w).
Definition well (ds : takings) : Prop := forall x p l c y p', ds x p = Some l -> In (c, (y, p')) l -> c < 2 /\ y = z_x B /\ p' = z_p B.
Lemma whole_good : good_up (whole B (z_use0 B)).
Proof. destruct (z_run _ B _ (or_introl eq_refl)) as (R & G & _). split; [exact R|]. split; [exact G|]. split; [apply (z_took _ B)|exact (z_quiet _ B)]. Qed.
Lemma lost_good : good_up (z_ask B ++ z_lost B).
Proof. destruct (z_none _ B) as (R & G & _ & C & Q). exact (conj R (conj G (conj C Q))). Qed.
Section One.
Variables (ds : takings) (up0 : list (g_ev b)) (u : g_ev a).
Hypothesis Up : good_up up0.
Hypothesis Uu : u = z_use0 A \/ u = z_use1 A.
Hypothesis Wl : well ds.
Local Abbreviation T := (tale ds up0 u).
Lemma tale_dn : dn T = whole A u.
Proof. unfold tale. now rewrite !dn_app, !(proj1 (dns_is _ _)), !(proj1 (upsw_is _ _ _)), !app_nil_r. Qed.
Lemma tale_up c : ups c T = match c with 0 => up0 | 1 => whole B (z_use0 B) | _ => [] end.
Proof. unfold tale. rewrite !ups_app, !(proj2 (dns_is _ _)), !(proj2 (upsw_is _ _ _)). destruct c as [|[|c]]; cbn; now rewrite ?app_nil_r. Qed.
Lemma tale_by : All_by ds orig T.
Proof. intros e I. unfold tale, dns, upsw in I. rewrite !in_app_iff, !in_map_iff in I. decompose [or and ex] I; subst; reflexivity. Qed.
Lemma tale_run : JRun T.
Proof.
  destruct (z_run _ A _ Uu) as (Ra & _). destruct whole_good as (Rb & _ & Cb & _), Up as (R0 & _ & C0 & _). destruct (z_asked _ A) as (A0 & A1 & _). unfold tale.
  assert (E1 : dn (dns ds (z_ask A)) = z_ask A) by apply dns_is.
  assert (S1 : JRun (dns ds (z_ask A))) by (apply (dns_run ds [] (z_ask A) (JR_here _ _)); [exact (g_front _ La _ _ Ra)|left; exact (z_unmade _ A)]).
  assert (S2 : JRun (dns ds (z_ask A) ++ upsw 0 (orig 0) up0)) by (apply upsw_run; [exact S1|now rewrite (proj2 (dns_is _ _))|intros j i E; rewrite E1; destruct (orig_of _ _ _ E) as [->| ->]; assumption]).
  assert (E2 : dn (dns ds (z_ask A) ++ upsw 0 (orig 0) up0) = z_ask A) by now rewrite dn_app, E1, (proj1 (upsw_is _ _ _)), app_nil_r.
  apply dns_run; [apply upsw_run; [exact S2|rewrite ups_app, (proj2 (dns_is _ _)), (proj2 (upsw_is _ _ _)); exact Rb|intros j i E; rewrite E2; destruct (orig_of _ _ _ E) as [->| ->]; assumption]|rewrite dn_app, E2, (proj1 (upsw_is _ _ _)), app_nil_r; exact Ra|].
  right. intros x p l c y p' E I. destruct (Wl _ _ _ _ _ _ E I) as (Lc & -> & ->). rewrite !ups_app, (proj2 (dns_is _ _)), !(proj2 (upsw_is _ _ _)). destruct c as [|[|c]]; [| |lia]; cbn; rewrite ?app_nil_r; assumption.
Qed.
Lemma nil_good : g_good b [] /\ ~ Desync_on (g_side b []).
Proof.
  destruct whole_good as (R & G & _ & Q). pose proof (g_good_front _ Lb [] _ G) as G0. split; [exact G0|]. intros D. apply Q. refine (side_stays _ _ (g_grows _ Lb [] _ R) (g_fair _ Lb _ (g_here _ Lb) G0) (g_fair _ Lb _ R G) (g_desync_stays _ Lb [] _ R G) D).
Qed.
Lemma tale_good : Goods a b T.
Proof. split; [rewrite tale_dn; apply (z_run _ A _ Uu)|intros c; rewrite tale_up; destruct c as [|[|c]]; [apply Up|apply whole_good|apply nil_good]]. Qed.
Lemma ups_quiet c : ~ Desync_on (g_side b (ups c T)).
Proof. rewrite tale_up. destruct c as [|[|c]]; [apply Up|apply whole_good|apply nil_good]. Qed.
Lemma tale_is : Link_desync a b T <-> Desync_on (g_side a (whole A u)) \/ Misdrawn (g_side a (dn T)) (fun c => g_side b (ups c T)) (snt_ a b T) (drew_ a b T).
Proof. rewrite (link_is _ _ La Lb _ tale_run tale_good), tale_dn. pose proof ups_quiet as Q. split; [intros [D|[(c & D)|D]]; [now left|destruct (Q _ D)|now right]|tauto]. Qed.
Lemma tale_drew x p c y p' : drew_ a b T x p c y p' -> exists l, ds x p = Some l /\ In (c, (y, p')) l.
Proof. intros (l & R & I). exists l. split; [exact (eq_sym (by_rec _ _ _ _ _ _ tale_by R))|exact I]. Qed.
Lemma tale_draws x p c l : Is_made (g_side a (whole A u)) x p -> ds x p = Some l -> In (c, (z_x B, z_p B)) l -> drew_ a b T x p c (z_x B) (z_p B).
Proof. intros M E I. exists l. split; [|exact I]. rewrite <- tale_dn in M. destruct (rec_there _ _ La _ _ _ tale_run M) as (r & R). pose proof (by_rec _ _ _ _ _ _ tale_by R) as Er. congruence. Qed.
Lemma tale_sent c j : Is_asked (g_side b (ups c T)) j -> forall o, snt_ a b T c j o <-> Some o = orig c j.
Proof.
  intros M o. destruct (sent_there _ _ Lb _ _ _ tale_run M) as (r & R). pose proof (by_sent _ _ _ _ _ _ tale_by R) as Er. split; [intros S; exact (by_sent _ _ _ _ _ _ tale_by S)|intros E; unfold snt_; rewrite E, <- Er; exact R].
Qed.
(** What the target octet of the client was made for. *)
Lemma target p : p = z_p A \/ p = z_p' A -> exists q, s_for (g_side a (dn T)) (z_x A) p q /\ s_deeds (g_side a (dn T)) (Asked q (z_0 A)) /\ Is_made (g_side a (whole A u)) (z_x A) p.
Proof.
  intros P. destruct (z_two _ A) as (_ & O & O' & M). destruct (z_run _ A _ Uu) as (R & G & F & N & _). rewrite tale_dn. assert (Mp : Is_made (g_side a (whole A u)) (z_x A) p) by (destruct (M u Uu); destruct P as [->| ->]; assumption).
  destruct Mp as [(q & Fq)|Z]; [|destruct (N _ _ Z)]. exists q. split; [exact Fq|]. split; [|left; eauto]. destruct (f_req _ (g_fair _ La _ R G) _ _ _ Fq) as (j & Aj & _). pose proof (F _ _ _ _ Fq Aj) as E. assert (Ow : z_own A (z_x A) p = true) by (destruct P as [->| ->]; assumption). rewrite Ow in E. now subst j.
Qed.
End One.
(** What the target octet of a server was made for. *)
Lemma source c : exists q, s_for (g_side b (whole B (z_use0 B))) (z_x B) (z_p B) q /\ s_deeds (g_side b (whole B (z_use0 B))) (Asked q (z_0 B)) /\ orig c (z_0 B) = Some (ClientRequest (if c =? 0 then z_0 A else z_1 A)).
Proof.
  destruct (z_two _ B) as (_ & O & _ & M). destruct (z_run _ B _ (or_introl eq_refl)) as (R & G & F & N & _). destruct (M _ (or_introl eq_refl)) as [[(q & Fq)|Z] _]; [|destruct (N _ _ Z)]. exists q. split; [exact Fq|].
  destruct (f_req _ (g_fair _ Lb _ R G) _ _ _ Fq) as (j & Aj & _). pose proof (F _ _ _ _ Fq Aj) as E. rewrite O in E. subst j. split; [exact Aj|]. unfold orig. rewrite Nat.eqb_refl. now destruct (c =? 0).
Qed.

(** ** The records *)
Definition one_ (c : nat) : option (list (nat * (g_X b * nat))) := Some [(c, (z_x B, z_p B))].
Definition ds_right : takings := fun x p => one_ (if z_own A x p then 0 else 1).
Definition ds_wrong : takings := fun x p => one_ (if z_own A x p then 1 else 0).
Definition ds_tail : takings := fun x p => if same_dec x then if p =? z_p A then ds_wrong x p else ds_right x p else ds_right x p.
Definition ds_own : takings := fun _ _ => Some [].
Definition ds_none : takings := fun _ _ => None.
Lemma well_one c : c < 2 -> forall l c' y p', one_ c = Some l -> In (c', (y, p')) l -> c' < 2 /\ y = z_x B /\ p' = z_p B.
Proof. intros L l c' y p' [= <-] [[= <- <- <-]|[]]. auto. Qed.
Lemma well_all : well ds_right /\ well ds_wrong /\ well ds_tail /\ well ds_own /\ well ds_none.
Proof.
  assert (R : well ds_right) by (intros x p l c y p' E I; refine (well_one _ _ _ _ _ _ E I); destruct (z_own A x p); lia).
  assert (W : well ds_wrong) by (intros x p l c y p' E I; refine (well_one _ _ _ _ _ _ E I); destruct (z_own A x p); lia).
  split; [exact R|]. split; [exact W|]. split; [|split; [intros x p l c y p' [= <-] []|discriminate]]. intros x p l c y p' E I. unfold ds_tail in E. destruct (same_dec x); [destruct (p =? z_p A)|]; [exact (W _ _ _ _ _ _ E I)|exact (R _ _ _ _ _ _ E I)|exact (R _ _ _ _ _ _ E I)].
Qed.
Local Abbreviation up_ := (whole B (z_use0 B)).
Local Abbreviation u0 := (z_use0 A).
Local Abbreviation u1 := (z_use1 A).
(** An execution, with these connections, each quiet by itself. *)
Definition Told (t : list jev) (up0 : list (g_ev b)) (u : g_ev a) : Prop := JRun t /\ Goods a b t /\ dn t = whole A u /\ (forall c, ups c t = match c with 0 => up0 | 1 => up_ | _ => [] end) /\ (~ Desync (s_deeds (g_side a (dn t)))) /\ forall c, ~ Desync_on (g_side b (ups c t)).
Lemma told ds up0 u : good_up up0 -> u = u0 \/ u = u1 -> well ds -> Told (tale ds up0 u) up0 u.
Proof. intros G U W. split; [now apply tale_run|]. split; [now apply tale_good|]. split; [apply tale_dn|]. split; [apply tale_up|]. split; [rewrite tale_dn; apply (z_run _ A _ U)|intros c; now apply ups_quiet]. Qed.
Lemma good_core t : JRun t -> Goods a b t -> ~ Link_desync a b t -> Core (Link_facts a b t).
Proof. intros R G N. now apply (link_exact _ _ La Lb). Qed.
Lemma bad_core t : JRun t -> Goods a b t -> Link_desync a b t -> ~ Core (Link_facts a b t).
Proof. intros R G N C. now apply (link_exact _ _ La Lb) in C. Qed.
Lemma recorded ds up0 u : (forall x p, ds x p <> None) -> On_record a b (tale ds up0 u).
Proof. intros N. split; [intros x p R; apply (N x p); exact (eq_sym (by_rec _ _ _ _ _ _ (tale_by _ _ _) R))|intros c j S; pose proof (by_sent _ _ _ _ _ _ (tale_by _ _ _) S) as E; discriminate E]. Qed.
Theorem right_fine : let t := tale ds_right up_ u0 in Told t up_ u0 /\ On_record a b t /\ ~ Link_desync a b t /\ Core (Link_facts a b t) /\ exists c y p', drew_ a b t (z_x A) (z_p A) c y p'.
Proof.
  cbn zeta. pose proof (told ds_right up_ u0 whole_good (or_introl eq_refl) (proj1 well_all)) as Td. pose proof Td as (R & G & Ed & Eu & _).
  assert (N : ~ Link_desync a b (tale ds_right up_ u0)).
  { rewrite (tale_is _ _ _ whole_good (or_introl eq_refl) (proj1 well_all)). intros [D|(x & p & q & i & c & y & p' & F & Aq & Dr & H)]; [exact (z_quiet _ A D)|]. rewrite Ed in F, Aq. pose proof (proj1 (proj2 (proj2 (z_run _ A _ (or_introl eq_refl)))) _ _ _ _ F Aq) as Ei.
    apply tale_drew in Dr as (l & [= <-] & [[= <- <- <-]|[]]). assert (Ew : ups (if z_own A x p then 0 else 1) (tale ds_right up_ u0) = up_) by (rewrite Eu; now destruct (z_own A x p)). rewrite Ew in H. destruct (z_run _ B _ (or_introl eq_refl)) as (_ & _ & Fb & Nb & _).
    destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [exact (Nb _ _ Z)|]. pose proof (Fb _ _ _ _ F' A') as Ej. rewrite (proj1 (proj2 (z_two _ B))) in Ej. subst j. apply Ne. apply (by_sent _ _ _ _ _ _ (tale_by _ _ _)) in S. injection S as ->. subst i. rewrite Nat.eqb_refl. now destruct (z_own A x p). }
  split; [exact Td|]. split; [now apply recorded|]. split; [exact N|]. split; [exact (good_core _ R G N)|]. destruct (target ds_right up_ u0 (or_introl eq_refl) _ (or_introl eq_refl)) as (_ & _ & _ & M). do 3 eexists. exact (tale_draws _ _ _ whole_good (or_introl eq_refl) (proj1 well_all) _ _ _ _ M eq_refl (or_introl eq_refl)).
Qed.
Lemma mis ds up0 u : good_up up0 -> u = u0 \/ u = u1 -> well ds -> ds (z_x A) (z_p A) = one_ 1 -> Link_desync a b (tale ds up0 u).
Proof.
  intros G U W E. apply (tale_is _ _ _ G U W). right. destruct (target ds up0 u U _ (or_introl eq_refl)) as (q & F & Aq & M). destruct (source 1) as (q' & F' & A' & O).
  exists (z_x A), (z_p A), q, (z_0 A), 1, (z_x B), (z_p B). split; [exact F|]. split; [exact Aq|]. split; [exact (tale_draws _ _ _ G U W _ _ _ _ M E (or_introl eq_refl))|]. right. exists q', (z_0 B), (ClientRequest (z_1 A)). cbn beta. rewrite tale_up. split; [exact F'|]. split; [exact A'|].
  split; [|intros [= X]; exact (proj2 (proj2 (z_asked _ A)) (eq_sym X))]. apply (tale_sent _ _ _ G U W); [rewrite tale_up; now exists q'|exact (eq_sym O)].
Qed.
Lemma target_wrong : ds_wrong (z_x A) (z_p A) = one_ 1.
Proof. unfold ds_wrong. now rewrite (proj1 (proj2 (z_two _ A))). Qed.
Theorem wrong_seen : let t := tale ds_wrong up_ u0 in Told t up_ u0 /\ On_record a b t /\ Link_desync a b t /\ ~ Core (Link_facts a b t).
Proof.
  cbn zeta. pose proof (told ds_wrong up_ u0 whole_good (or_introl eq_refl) (proj1 (proj2 well_all))) as Td. pose proof Td as (R & G & _). pose proof (mis _ _ _ whole_good (or_introl eq_refl) (proj1 (proj2 well_all)) target_wrong) as D.
  split; [exact Td|]. split; [now apply recorded|]. split; [exact D|exact (bad_core _ R G D)].
Qed.
Theorem tail_seen : let t := tale ds_tail up_ u0 in Told t up_ u0 /\ On_record a b t /\ Link_desync a b t /\ ~ Core (Link_facts a b t) /\ drew_ a b t (z_x A) (z_p' A) 0 (z_x B) (z_p B) /\ drew_ a b t (z_x A) (z_p A) 1 (z_x B) (z_p B).
Proof.
  cbn zeta. assert (W : well ds_tail) by apply well_all. pose proof (told ds_tail up_ u0 whole_good (or_introl eq_refl) W) as Td. pose proof Td as (R & G & _). destruct (z_two _ A) as (Ne & O & O' & _).
  assert (E : ds_tail (z_x A) (z_p A) = one_ 1) by (unfold ds_tail; destruct (same_dec (z_x A)) as [_|X]; [|now destruct X]; rewrite Nat.eqb_refl; exact target_wrong).
  assert (E' : ds_tail (z_x A) (z_p' A) = one_ 0) by (unfold ds_tail, ds_right; rewrite O'; destruct (same_dec (z_x A)); [|reflexivity]; destruct (Nat.eqb_spec (z_p' A) (z_p A)) as [X|X]; [now destruct Ne|reflexivity]).
  pose proof (mis _ _ _ whole_good (or_introl eq_refl) W E) as D. split; [exact Td|]. split; [apply recorded; intros x p; unfold ds_tail; destruct (same_dec x); [destruct (p =? z_p A)|]; discriminate|]. split; [exact D|]. split; [exact (bad_core _ R G D)|].
  destruct (target ds_tail up_ u0 (or_introl eq_refl) _ (or_introl eq_refl)) as (_ & _ & _ & M), (target ds_tail up_ u0 (or_introl eq_refl) _ (or_intror eq_refl)) as (_ & _ & _ & M'). split; [exact (tale_draws _ _ _ whole_good (or_introl eq_refl) W _ _ _ _ M' E' (or_introl eq_refl))|exact (tale_draws _ _ _ whole_good (or_introl eq_refl) W _ _ _ _ M E (or_introl eq_refl))].
Qed.
Lemma undrawn ds : well ds -> (forall x p l, ds x p = Some l -> l = []) -> ~ Link_desync a b (tale ds up_ u0).
Proof. intros W H. rewrite (tale_is _ _ _ whole_good (or_introl eq_refl) W). intros [D|(x & p & q & i & c & y & p' & _ & _ & Dr & _)]; [exact (z_quiet _ A D)|]. apply tale_drew in Dr as (l & E & I). now rewrite (H _ _ _ E) in I. Qed.
Theorem own_fine : let t := tale ds_own up_ u0 in Told t up_ u0 /\ On_record a b t /\ ~ Link_desync a b t /\ Core (Link_facts a b t).
Proof.
  cbn zeta. assert (W : well ds_own) by apply well_all. pose proof (told ds_own up_ u0 whole_good (or_introl eq_refl) W) as Td. pose proof Td as (R & G & _). assert (N : ~ Link_desync a b (tale ds_own up_ u0)) by (apply (undrawn _ W); now intros x p l [= <-]).
  split; [exact Td|]. split; [now apply recorded|]. split; [exact N|exact (good_core _ R G N)].
Qed.
Theorem lost_seen : let t := tale ds_right (z_ask B ++ z_lost B) u0 in Told t (z_ask B ++ z_lost B) u0 /\ On_record a b t /\ Link_desync a b t /\ ~ Core (Link_facts a b t).
Proof.
  cbn zeta. assert (W : well ds_right) by apply well_all. pose proof (told ds_right _ u0 lost_good (or_introl eq_refl) W) as Td. pose proof Td as (R & G & _).
  assert (D : Link_desync a b (tale ds_right (z_ask B ++ z_lost B) u0)).
  { apply (tale_is _ _ _ lost_good (or_introl eq_refl) W). right. destruct (target ds_right (z_ask B ++ z_lost B) u0 (or_introl eq_refl) _ (or_introl eq_refl)) as (q & F & Aq & M). exists (z_x A), (z_p A), q, (z_0 A), 0, (z_x B), (z_p B). split; [exact F|]. split; [exact Aq|].
    assert (E : ds_right (z_x A) (z_p A) = one_ 0) by (unfold ds_right; now rewrite (proj1 (proj2 (z_two _ A)))). split; [exact (tale_draws _ _ _ lost_good (or_introl eq_refl) W _ _ _ _ M E (or_introl eq_refl))|]. left. cbn beta. rewrite tale_up. apply (z_none _ B). }
  split; [exact Td|]. split; [now apply recorded|]. split; [exact D|exact (bad_core _ R G D)].
Qed.
(** Two errors that meet: the last clause is of what is used in the end. *)
Theorem detour_seen : let t := tale ds_wrong up_ u1 in Told t up_ u1 /\ On_record a b t /\ Link_desync a b t /\ ~ Core (Link_facts a b t) /\
  s_takes (g_side a (dn t)) (z_x A) (z_p A) (z_1 A) /\ drew_ a b t (z_x A) (z_p A) 1 (z_x B) (z_p B) /\ exists q j, s_for (g_side b (ups 1 t)) (z_x B) (z_p B) q /\ s_deeds (g_side b (ups 1 t)) (Asked q j) /\ snt_ a b t 1 j (ClientRequest (z_1 A)).
Proof.
  cbn zeta. assert (W : well ds_wrong) by apply well_all. pose proof (told ds_wrong up_ u1 whole_good (or_intror eq_refl) W) as Td. pose proof Td as (R & G & _). pose proof (mis _ _ _ whole_good (or_intror eq_refl) W target_wrong) as D.
  split; [exact Td|]. split; [now apply recorded|]. split; [exact D|]. split; [exact (bad_core _ R G D)|]. split; [rewrite tale_dn; apply (z_took _ A)|]. destruct (target ds_wrong up_ u1 (or_intror eq_refl) _ (or_introl eq_refl)) as (_ & _ & _ & M).
  split; [exact (tale_draws _ _ _ whole_good (or_intror eq_refl) W _ _ _ _ M target_wrong (or_introl eq_refl))|]. destruct (source 1) as (q' & F' & A' & O). exists q', (z_0 B). rewrite tale_up. split; [exact F'|]. split; [exact A'|]. apply (tale_sent _ _ _ whole_good (or_intror eq_refl) W); [rewrite tale_up; now exists q'|exact (eq_sym O)].
Qed.
Theorem unknown_quiet : let t := tale ds_none up_ u0 in Told t up_ u0 /\ ~ Link_desync a b t /\ Core (Link_facts a b t) /\ Rec_of a b t (z_x A) (z_p A) None /\
  exists t', Told t' up_ u0 /\ Link_desync a b t' /\ dn t' = dn t /\ forall c, ups c t' = ups c t.
Proof.
  cbn zeta. assert (W : well ds_none) by apply well_all. pose proof (told ds_none up_ u0 whole_good (or_introl eq_refl) W) as Td. pose proof Td as (R & G & _). assert (N : ~ Link_desync a b (tale ds_none up_ u0)) by (apply (undrawn _ W); discriminate).
  split; [exact Td|]. split; [exact N|]. split; [exact (good_core _ R G N)|]. split.
  - destruct (target ds_none up_ u0 (or_introl eq_refl) _ (or_introl eq_refl)) as (_ & _ & _ & M). rewrite <- (tale_dn ds_none up_ u0) in M. destruct (rec_there _ _ La _ _ _ R M) as (r & Rc). pose proof (by_rec _ _ _ _ _ _ (tale_by _ _ _) Rc) as ->. exact Rc.
  - exists (tale ds_wrong up_ u0). destruct wrong_seen as (Td' & _ & D & _). split; [exact Td'|]. split; [exact D|]. split; [now rewrite !tale_dn|intros c; now rewrite !tale_up].
Qed.
End Any.
