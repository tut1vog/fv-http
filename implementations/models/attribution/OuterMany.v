(** * DELTA-O72-A (file OuterMany): clients that speak the grammar and clients
      that may send anything, side by side, in SD 2.2

    [FSFinal], [FSTake] and [FSMany] are of any kind of connection that is
    [TRLink.Lawful]; only the instances of HTTP/1.1 ask for a run of HF.  So
    nothing of SD has to be changed to have other clients in it.

    - [kind], [both]: two kinds of connection that speak of the same lines are
      one kind, of which each connection is of the one or of the other.
      [both_lawful], [both_wider]: what SD 2.2 asks of a kind it has, if each
      of the two has it;
    - [clients]: a connection is the one of SD 2.2 as it is ([engine1],
      [side22]), or an [OuterConn.outer_engine].  [strict_same]: of the first
      nothing is changed, the verdict on it is that of SD 2.2, word for word;
    - [mixed_exact], [mixed_stays], [mixed_source], [mixed_registers]: with any number of
      such clients, and connections upstream of any lawful kind, what FS has
      of many clients;
    - [mixed_is]: what is wrong, kind by kind.  A client that may send
      anything has a part of it only through what was written to it and what
      it used, and through its requests as the proxy read them;
    - [Mixed_open]: where it is not known for which request a client used an
      octet, the whole is open.  The three states are as in SD 2.2.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn QARead QABound TRCommon TROrigin TRGate TRDesync TRBreach TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkReal TRMany FSCandSide FSCandState FSJoin FSFinal FSFinalNine FSTake FSMany.
From FvHttp Require TRMade1.
From DMAttr Require Import OuterConn.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Two kinds of connection as one *)
Record kind (L X : Type) := Kind { k_ev : Type; k_run : list k_ev -> Prop; k_good : list k_ev -> Prop; k_side : list k_ev -> side L X; k_came : list k_ev -> X -> nat -> Prop }.
Arguments Kind {L X}. Arguments k_ev {L X}. Arguments k_run {L X}. Arguments k_good {L X}. Arguments k_side {L X}. Arguments k_came {L X}.
(** The base of it is the run itself, with its labels. *)
Definition as_engine {L X} (k : kind L X) : engine := Engine (k_ev k) L X (k_run k) (k_good k) (k_side k) (k_came k) (k_ev k) (fun t => t) (k_run k).
Definition kind_of (g : engine) (s : list (g_ev g) -> side (g_L g) (g_X g)) : kind (g_L g) (g_X g) := Kind (g_ev g) (g_run g) (g_good g) s (g_came g).
Lemma steady_kind {L X} (k : kind L X) : Steady (as_engine k). Proof. intros t e. exists [e]. reflexivity. Qed.
Theorem kind_lawful (g : engine) s : Lawful (with_side g s) -> Lawful (as_engine (kind_of g s)).
Proof. intros K. destruct K. constructor; try assumption; cbn; auto. intros t e _ R. exists [e]. auto. Qed.
Theorem kind_wider (g : engine) s0 s : Wider (with_side g s0) s -> Wider (as_engine (kind_of g s0)) s.
Proof. intros K. destruct K. constructor; assumption. Qed.

Section Both.
Context {L X : Type}.
Variables k1 k2 : kind L X.
Local Abbreviation ev := (k_ev k1 + k_ev k2)%type.
Definition lefts (t : list ev) : list (k_ev k1) := flat_map (fun e => match e with inl e => [e] | inr _ => [] end) t.
Definition rights (t : list ev) : list (k_ev k2) := flat_map (fun e => match e with inl _ => [] | inr e => [e] end) t.
Lemma lefts_map l : lefts (map inl l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. change (e :: lefts (map inl l) = e :: l). now rewrite IH. Qed.
Lemma rights_map l : rights (map inr l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. change (e :: rights (map inr l) = e :: l). now rewrite IH. Qed.
Definition no_side : side L X := Side _ _ (fun _ => False) (fun _ => False) (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False) (fun _ _ _ => False) (fun _ _ => False).
(** A connection is of the kind that its first event is of. *)
Definition of_both {A} (none : A) (f : list (k_ev k1) -> A) (g : list (k_ev k2) -> A) (t : list ev) : A := match t with [] => none | inl _ :: _ => f (lefts t) | inr _ :: _ => g (rights t) end.
Inductive both_run : list ev -> Prop :=
| B_none : both_run []
| B_one e l : k_run k1 (e :: l) -> both_run (map inl (e :: l))
| B_two e l : k_run k2 (e :: l) -> both_run (map inr (e :: l)).
Definition both (s1 : list (k_ev k1) -> side L X) (s2 : list (k_ev k2) -> side L X) : kind L X :=
  Kind ev both_run (of_both True (k_good k1) (k_good k2)) (of_both no_side s1 s2) (of_both (fun _ _ => False) (k_came k1) (k_came k2)).
Lemma of_left {A} (n : A) f g e l : of_both n f g (map inl (e :: l)) = f (e :: l). Proof. change (f (lefts (map inl (e :: l))) = f (e :: l)). now rewrite lefts_map. Qed.
Lemma of_right {A} (n : A) f g e l : of_both n f g (map inr (e :: l)) = g (e :: l). Proof. change (g (rights (map inr (e :: l))) = g (e :: l)). now rewrite rights_map. Qed.
Lemma split_left (l : list (k_ev k1)) (t t' : list ev) : map inl l = t ++ t' -> exists a b, l = a ++ b /\ t = map inl a /\ t' = map inl b.
Proof. intros E. apply map_eq_app in E as (a & b & -> & <- & <-). eauto. Qed.
Lemma split_right (l : list (k_ev k2)) (t t' : list ev) : map inr l = t ++ t' -> exists a b, l = a ++ b /\ t = map inr a /\ t' = map inr b.
Proof. intros E. apply map_eq_app in E as (a & b & -> & <- & <-). eauto. Qed.
(** A front of a run is nothing, or of the same kind. *)
Lemma both_split t t' : both_run (t ++ t') -> t = [] \/ (exists e l b, t = map inl (e :: l) /\ t' = map inl b /\ k_run k1 ((e :: l) ++ b)) \/ (exists e l b, t = map inr (e :: l) /\ t' = map inr b /\ k_run k2 ((e :: l) ++ b)).
Proof.
  intros R. inversion R as [E|e l R0 E|e l R0 E].
  - symmetry in E. apply app_eq_nil in E as [-> _]. now left.
  - apply (split_left (e :: l)) in E as (a & b & E & -> & ->). destruct a as [|e' a]; [now left|]. right. left. exists e', a, b. rewrite <- E. auto.
  - apply (split_right (e :: l)) in E as (a & b & E & -> & ->). destruct a as [|e' a]; [now left|]. right. right. exists e', a, b. rewrite <- E. auto.
Qed.
Lemma run_right e l : both_run (map inr (e :: l)) -> k_run k2 (e :: l).
Proof.
  intros R. destruct (both_split (map inr (e :: l)) []) as [E|[(a & m & b & E & _)|(a & m & b & E & Eb & R')]]; [rewrite app_nil_r; exact R|discriminate E|discriminate E|].
  symmetry in Eb. apply map_eq_nil in Eb as ->. rewrite app_nil_r in R'. apply (f_equal rights) in E. rewrite !rights_map in E. now rewrite E.
Qed.
Lemma no_fair : Fair no_side.
Proof.
  constructor; cbn; try (intros; contradiction). split.
  - intros _ [D|[D|[D|D]]]; [destruct D; assumption|destruct D as (? & ? & ? & ? & ? & ? & ? & ? & [] & _)|destruct D; assumption|destruct D as (? & ? & ? & [] & _)].
  - intros _. constructor; intros; contradiction.
Qed.
Lemma no_desync : ~ Desync (s_deeds no_side).
Proof. apply (f_exact _ no_fair). constructor; cbn; intros; contradiction. Qed.
Lemma no_wrong : ~ Desync_on no_side.
Proof. rewrite (side_desync _ no_fair). intros [D|(l & p & n & [] & _)]. unfold Acts_of in D. apply (acts_desync _ _ _ _ (f_plain _ no_fair)) in D as [D|(x & p & n & [] & _)]. exact (no_desync D). Qed.
Lemma no_grows s : Grows no_side s. Proof. constructor; cbn; intros; contradiction. Qed.
Lemma no_asked j : ~ Is_asked no_side j. Proof. intros (q & []). Qed.
Lemma no_made x p : ~ Is_made no_side x p. Proof. intros [(q & [])|[]]. Qed.
Variables (s1 : list (k_ev k1) -> side L X) (s2 : list (k_ev k2) -> side L X).
Local Abbreviation E1 := (as_engine (Kind (k_ev k1) (k_run k1) (k_good k1) s1 (k_came k1))).
Local Abbreviation E2 := (as_engine (Kind (k_ev k2) (k_run k2) (k_good k2) s2 (k_came k2))).
Theorem both_lawful : Lawful E1 -> Lawful E2 -> Lawful (as_engine (both s1 s2)).
Proof.
  intros K1 K2. constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run as_engine both k_ev k_run k_good k_side k_came].
  - constructor.
  - intros j. exact (no_asked j).
  - intros x p. exact (no_made x p).
  - intros t t' R. destruct (both_split _ _ R) as [->|[(e & l & b & -> & _ & R')|(e & l & b & -> & _ & R')]]; [constructor|constructor; exact (g_front _ K1 _ _ R')|constructor; exact (g_front _ K2 _ _ R')].
  - intros t t'. destruct t as [|[e|e] t]; [intros _; exact I| |]; unfold of_both; cbn [app]; unfold lefts, rights; cbn [flat_map]; rewrite flat_map_app, app_assoc; [exact (g_good_front _ K1 _ _)|exact (g_good_front _ K2 _ _)].
  - intros t R. destruct R as [|e l R'|e l R']; [intros _; exact no_fair|rewrite !of_left; exact (g_fair _ K1 _ R')|rewrite !of_right; exact (g_fair _ K2 _ R')].
  - intros t t' R. destruct (both_split _ _ R) as [->|[(e & l & b & -> & -> & R')|(e & l & b & -> & -> & R')]]; [apply no_grows| |]; rewrite <- map_app; cbn [app]; rewrite ?of_left, ?of_right; [exact (g_grows _ K1 _ _ R')|exact (g_grows _ K2 _ _ R')].
  - intros t j R. destruct R as [|e l R'|e l R']; [right; apply no_asked|rewrite !of_left; exact (g_asked_dec _ K1 _ j R')|rewrite !of_right; exact (g_asked_dec _ K2 _ j R')].
  - intros t x p R. destruct R as [|e l R'|e l R']; [right; apply no_made|rewrite !of_left; exact (g_made_dec _ K1 _ x p R')|rewrite !of_right; exact (g_made_dec _ K2 _ x p R')].
  - intros t x p R. destruct R as [|e l R'|e l R']; [intros _ _ []|rewrite !of_left; exact (g_known _ K1 _ x p R')|rewrite !of_right; exact (g_known _ K2 _ x p R')].
  - intros t t' x p R. destruct (both_split _ _ R) as [->|[(e & l & b & -> & -> & R')|(e & l & b & -> & -> & R')]]; [intros []| |]; rewrite <- map_app; cbn [app]; rewrite ?of_left, ?of_right; [exact (g_came_stays _ K1 _ _ x p R')|exact (g_came_stays _ K2 _ _ x p R')].
  - intros t t' R. destruct (both_split _ _ R) as [->|[(e & l & b & -> & -> & R')|(e & l & b & -> & -> & R')]].
    + intros _ D. destruct (no_desync D).
    + rewrite <- map_app. cbn [app]. rewrite !of_left. exact (g_desync_stays _ K1 _ _ R').
    + rewrite <- map_app. cbn [app]. rewrite !of_right. exact (g_desync_stays _ K2 _ _ R').
  - auto.
  - reflexivity.
  - intros t e _ R. exists [e]. auto.
Qed.
Lemma few_both : (forall t, k_run k1 t -> exists l, forall x p, Is_made (s1 t) x p -> In (x, p) l) -> (forall t, k_run k2 t -> exists l, forall x p, Is_made (s2 t) x p -> In (x, p) l) ->
  forall t, both_run t -> exists l, forall x p, Is_made (of_both no_side s1 s2 t) x p -> In (x, p) l.
Proof. intros F1 F2 t R. destruct R as [|e l R|e l R]; [exists []; intros x p M; destruct (no_made _ _ M)|rewrite of_left; auto|rewrite of_right; auto]. Qed.
Theorem both_wider s1' s2' : Wider E1 s1' -> Wider E2 s2' -> Wider (as_engine (both s1 s2)) (of_both no_side s1' s2').
Proof.
  intros K1 K2. constructor; cbn [g_ev g_L g_X g_run g_side as_engine both k_ev k_run k_side].
  - intros [|[e|e] t] q j; [intros []|exact (wd_asked _ _ K1 _ q j)|exact (wd_asked _ _ K2 _ q j)].
  - intros [|[e|e] t] x p q; [intros []|exact (wd_for _ _ K1 _ x p q)|exact (wd_for _ _ K2 _ x p q)].
  - intros [|[e|e] t] x p; [intros []|exact (wd_none _ _ K1 _ x p)|exact (wd_none _ _ K2 _ x p)].
  - intros [|[e|e] t] x p n; [reflexivity|exact (wd_takes _ _ K1 _ x p n)|exact (wd_takes _ _ K2 _ x p n)].
  - intros t x p R. destruct R as [|e l R|e l R]; [auto|rewrite !of_left; exact (wd_made _ _ K1 _ x p R)|rewrite !of_right; exact (wd_made _ _ K2 _ x p R)].
  - intros t x p R. destruct R as [|e l R|e l R]; [auto|rewrite !of_left; exact (wd_back _ _ K1 _ x p R)|rewrite !of_right; exact (wd_back _ _ K2 _ x p R)].
  - exact (few_both (wd_few _ _ K1) (wd_few _ _ K2)).
Qed.
End Both.

(** ** The client of SD 2.2, or any *)
Lemma outer_wider : Wider outer_engine oside.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_side outer_engine]; auto; [reflexivity|]. intros t _. exists (map (pair tt) (seq 0 (length (made t)))). intros [] p M. apply made_is in M. apply in_map, in_seq. lia.
Qed.
Section Clients.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation strict := (engine1 r cc sc).
Local Abbreviation S0 := (kind_of strict (g_side strict)).
Local Abbreviation O0 := (kind_of outer_engine oside).
Definition clients : engine := as_engine (both S0 O0 (g_side strict) oside).
Definition sclients : list (g_ev clients) -> side bool unit := of_both S0 O0 no_side (side22 r cc sc) oside.
Theorem clients_lawful : Lawful clients.
Proof. apply both_lawful; [exact (kind_lawful strict (g_side strict) (lawful1 r cc sc So))|exact (kind_lawful outer_engine oside outer_lawful)]. Qed.
Theorem clients22_lawful : Lawful (with_side clients sclients).
Proof. exact (both_lawful S0 O0 (side22 r cc sc) oside (kind_lawful strict (side22 r cc sc) (lawful22 r cc sc So)) (kind_lawful outer_engine oside outer_lawful)). Qed.
Theorem clients_wider : Wider clients sclients.
Proof. exact (both_wider S0 O0 (g_side strict) oside (side22 r cc sc) oside (kind_wider strict (g_side strict) (side22 r cc sc) (wider_of r cc sc Http1)) (kind_wider outer_engine oside oside outer_wider)). Qed.
Lemma clients_steady : Steady clients. Proof. exact (steady_kind _). Qed.
(** A strict client is judged as it was, and the other is read by
    [OuterConn]. *)
Theorem strict_same e l : sclients (map inl (e :: l)) = side22 r cc sc (e :: l). Proof. exact (of_left S0 O0 _ _ _ e l). Qed.
Theorem outer_same e l : sclients (map inr (e :: l)) = oside (e :: l). Proof. exact (of_right S0 O0 _ _ _ e l). Qed.
(** What is open at a client's end. *)
Definition Client_open (t : list (g_ev clients)) : Prop := of_both S0 O0 False (fun l => Unsettled (TRMade1.conn l)) Unsure t.

(** ** Many of them, and what is upstream *)
Section Up.
Variables (b : engine) (sb : list (g_ev b) -> side (g_L b) (g_X b)).
Hypothesis Lb : Lawful b.
Hypothesis Lb' : Lawful (with_side b sb).
Variable Ub : list (g_ev b) -> Prop.
Local Abbreviation M := (many clients).
Local Abbreviation mev := (jev M b).
Local Abbreviation La := clients_lawful.
Local Abbreviation La' := clients22_lawful.
Definition Mixed_viol : list mev -> Prop := Many_desync clients b sclients sb.
Definition Mixed_open (t : list mev) : Prop := (exists k, Client_open (at_c k (dn M b t))) \/ exists c, Ub (ups M b c t).
Definition Mixed_pending (t : list mev) : Prop := ~ Mixed_viol t /\ Mixed_open t.
Definition Mixed_safe (t : list mev) : Prop := ~ Mixed_viol t /\ ~ Mixed_open t.
Theorem mixed_exact t : JRun M b t -> Goods M b t -> (Core (Many_facts clients b sclients sb t) <-> ~ Mixed_viol t).
Proof. exact (many22_exact clients b sclients sb La Lb La' Lb' clients_wider clients_steady t). Qed.
Theorem mixed_stays t t' : JRun M b (t ++ t') -> Goods M b (t ++ t') -> Mixed_viol t -> Mixed_viol (t ++ t').
Proof. exact (many22_stays clients b sclients sb La Lb La' Lb' clients_wider clients_steady t t'). Qed.
Theorem mixed_source t k x p i : JRun M b t -> Goods M b t -> On_record M b t -> ~ Mixed_viol t -> s_takes (sclients (at_c k (dn M b t))) x p i -> exists l, Rec_of M b t (k, x) p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (sb (ups M b c t)) y p' q' /\ s_deeds (sb (ups M b c t)) (Asked q' j) /\ Is_asked (g_side b (ups M b c t)) j /\ Sent_for clients b t c j k i.
Proof. intros R G. exact (many22_source clients b sclients sb La Lb La' Lb' clients_wider clients_steady t R G k x p i). Qed.
(** A program that is as [FSTake.Registers22] asks, with the octets of which
    it is not known for what they were used among what is open. *)
Theorem mixed_registers t (w : real22 M b) : Registers22 M b (sidesF clients sclients) sb Mixed_open t w -> JRun M b t -> Goods M b t -> Mixed_safe t -> ~ Real22_desync M b w /\ ~ r_open _ _ w.
Proof. intros K R G. exact (registers_safe clients b sclients sb La Lb La' Lb' clients_wider clients_steady Mixed_open t w K R G). Qed.

(** *** What is wrong, kind by kind *)
Section At.
Variable t : list mev.
Hypothesis R : JRun M b t.
Hypothesis G : Goods M b t.
Local Abbreviation at_ k := (at_c k (dn M b t)).
Definition Strict_at (k : nat) (l : list (g_ev strict)) : Prop := l <> [] /\ at_ k = map inl l.
Definition Outer_at (k : nat) (l : list oev) : Prop := l <> [] /\ at_ k = map inr l.
Lemma client_run k : both_run S0 O0 (at_ k). Proof. exact (jrun_dn M b (many_lawful clients La clients_steady) t R k). Qed.
Theorem kinds_of k : at_ k = [] \/ (exists l, Strict_at k l /\ g_run strict l) \/ exists l, Outer_at k l /\ orun l.
Proof.
  pose proof (client_run k) as Q. unfold Strict_at, Outer_at. inversion Q as [E|e l Ru E|e l Ru E]; [now left|right; left|right; right]; exists (e :: l); (split; [split; [discriminate|exact (eq_sym E)]|exact Ru]).
Qed.
Theorem mixed_is : Mixed_viol t <->
  (* on the connection of a strict client, as SD 2.2 has it *)
  (exists k l, Strict_at k l /\ Desync_on (side22 r cc sc l)) \/
  (* on that of any other *)
  (exists k l, Outer_at k l /\ (Request_off l \/ Response_off l \/ Misused l)) \/
  (* upstream *)
  (exists c, Desync_on (sb (ups M b c t))) \/
  (* a client was given what was made for another request *)
  Crosswise22 clients b sclients sb t \/ exists c j, Many_early clients b sclients sb t c j.
Proof.
  unfold Mixed_viol. rewrite (many22_is clients b sclients sb La Lb La' Lb' clients_wider clients_steady t R G).
  assert (Q : (exists k, Desync_on (sclients (at_ k))) <-> (exists k l, Strict_at k l /\ Desync_on (side22 r cc sc l)) \/ exists k l, Outer_at k l /\ (Request_off l \/ Response_off l \/ Misused l)).
  { split.
    - intros (k & D). destruct (kinds_of k) as [E|[(l & [N E] & _)|(l & [N E] & Ru)]]; [exfalso|left|right]; [|exists k, l|exists k, l]; [|split; [split; assumption|]|split; [split; assumption|]]; rewrite E in D; [|destruct l as [|e l]; [congruence|]..].
      + exact (no_wrong D).
      + rewrite strict_same in D. exact D.
      + rewrite outer_same in D. now apply (oside_desync _ Ru).
    - intros [(k & l & [N E] & D)|(k & l & [N E] & D)]; exists k; (destruct l as [|e l]; [congruence|]); rewrite E.
      + rewrite strict_same. exact D.
      + rewrite outer_same. assert (Ru : orun (e :: l)) by (pose proof (client_run k) as Q; rewrite E in Q; exact (run_right S0 O0 e l Q)).
        now apply (oside_desync _ Ru). }
  rewrite Q. tauto.
Qed.
End At.
End Up.
End Clients.
