(** * SD-2.1-B2 (file TRRelay): the source of every octet through an
      intermediary

    [TRDesyncVia] has an intermediary that gives a response as a whole,
    made of one response upstream.  Here it is said of every octet that it
    writes from which octets upstream it was taken.  Nothing is said of a
    version: each connection is a [side], what [TRSpots] has of one.

    - [Fair]: what is asked of a connection.  It speaks of that one alone;
      [TRSides] has it for HTTP/1.1, HTTP/2 and HTTP/3;
    - [snt c j o]: request [j] on connection [c] upstream was sent for
      [o]; [drew x p c y p']: octet [p] that the client's side was given
      was taken from octet [p'] of connection [c].  An octet may be taken
      from many, or from none: then it is the intermediary's own;
    - [relay_exact]: the frozen core of all of it holds exactly where there
      is no desync.  [relay_is]: the desync is one on some connection, or
      [Misdrawn]: an octet that was made for one request of the client is
      taken from what was made for a request sent for another, or for none;
    - [chain_right]: without a desync, where it is on record what the
      client uses, what that was taken from, the request that was made for
      and what it was sent for, it was sent for the request of the use.
      [chain_there]: nor is it known to be made for none.  Neither says
      that there is such a record;
      [detour_seen]: an octet used for another request than it was given
      out for is a desync, also if the one it was taken from was of the
      very request it is used for.  So two faults do not cancel out here;
    - [lent_same]: with a right to serve another request ([May]), the
      desync of [TRDesync.Desync_] is that of the octets taken without the
      right.  Neither the facts nor the clauses need to know of it;
    - [from_starts], [starts_enough]: judged by where each response begins,
      a fault in what follows is missed; if each response is of one piece,
      nothing is;
    - [links_right]: what an implementation has to show. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRCross TRDesync TRDesyncVia TRBreach TRUnits TRSpots.
Import ListNotations.
Set Default Goal Selector "!".

(** ** A connection *)
Record side (L X : Type) := Side {
  s_facts : @fact nat L -> Prop; s_deeds : deed L -> Prop;                (* by its messages *)
  s_takes : X -> nat -> nat -> Prop;                                      (* an octet is used for a request *)
  s_for : X -> nat -> L * nat -> Prop; s_none : X -> nat -> Prop;         (* what it was made for *)
  s_took : L -> nat -> nat -> Prop; s_unsent : L -> nat -> Prop }.        (* units in no message *)
Arguments s_facts {L X}. Arguments s_deeds {L X}. Arguments s_takes {L X}. Arguments s_for {L X}. Arguments s_none {L X}. Arguments s_took {L X}. Arguments s_unsent {L X}.
Section Side.
Context {L X : Type}.
Variable a : side L X.
Definition Parts_of := Parts (s_facts a) (s_takes a) (s_for a) (s_none a).
Definition Acts_of := Acts (s_deeds a) (s_takes a) (s_for a) (s_none a).
Definition Stray_on : Prop := Strays (s_deeds a) (s_takes a) (s_for a) (s_none a).
Definition Loose_on : Prop := D_unsourced (s_took a) (s_unsent a).
Definition Desync_on : Prop := Spot_desync (s_deeds a) (s_takes a) (s_for a) (s_none a) (s_took a) (s_unsent a).
Record Fair : Prop := {
  f_in : forall f, s_facts a f -> match f with Says _ | Exits _ _ => True | _ => False end;
  f_plain : forall d, s_deeds a d -> plain d;
  f_exact : Core (s_facts a) <-> ~ Desync (s_deeds a);
  f_req : forall x p q, s_for a x p q -> exists j, s_deeds a (Asked q j) /\ (forall n, s_deeds a (Asked q n) -> n = j) /\
    (exists c, s_facts a (Says c) /\ c_at c = q /\ Some_unit c /\ c_who c = Some j) /\ forall c n, s_facts a (Says c) -> c_at c = q -> c_who c = Some n -> n = j;
  f_one : forall l p n n', s_took a l p n -> s_took a l p n' -> n = n';
  f_once : ~ Loose_on -> forall x p n n', s_takes a x p n -> s_takes a x p n' -> n = n' \/ Desync (s_deeds a) \/ Stray_on;
  f_cause : ~ Loose_on -> forall x p n, s_takes a x p n -> (exists q, s_for a x p q) \/ s_none a x p;
  f_for : forall x p q q', s_for a x p q -> s_for a x p q' -> q = q';
  f_not : forall x p q, s_for a x p q -> ~ s_none a x p;
  f_place : forall q q' j, s_deeds a (Asked q j) -> s_deeds a (Asked q' j) -> q = q';
  f_owner : forall q i j, s_deeds a (Asked q i) -> s_deeds a (Asked q j) -> i = j;
  f_last : forall q j c, s_deeds a (Asked q j) -> s_facts a (Says c) -> c_at c = q -> Some_unit c -> c_last c = true }.
Hypothesis F : Fair.
Lemma side_out : Core Parts_of -> ~ Desync Acts_of.
Proof. exact (parts_out _ _ _ _ _ (f_plain F) (f_exact F) (f_req F)). Qed.
Lemma side_in : ~ Loose_on -> ~ Desync Acts_of -> Core Parts_of.
Proof. intros N. exact (parts_in _ _ _ _ _ (f_in F) (f_plain F) (f_exact F) (f_req F) (f_once F N)). Qed.
Lemma side_desync : Desync_on <-> Desync Acts_of \/ Loose_on.
Proof.
  unfold Desync_on, Loose_on, Acts_of. rewrite (spots_desync _ _ _ _ (f_plain F)), desync_u_is, (acts_desync _ _ _ _ (f_plain F)). tauto.
Qed.
Lemma side_answers p q : Parts_of (Answers p q) <-> Acts_of (Made_at p q).
Proof. split; [intros (x & n & q0 & -> & -> & H)%(parts_answers _ _ _ _ (f_in F)); now constructor|intros (x & n & q0 & -> & -> & H)%(up_made _ _ _ _ (f_plain F)); now constructor]. Qed.
Lemma side_stray p : Parts_of (Stray p) <-> Acts_of (Made_unasked p).
Proof. split; [intros (x & n & -> & H)%(parts_stray _ _ _ _ (f_in F)); now constructor|intros (x & n & -> & H)%(up_unasked _ _ _ _ (f_plain F)); now constructor]. Qed.
Lemma side_plain m r : ~ Parts_of (Relays m r).
Proof. intros H. exact (parts_inner _ _ _ _ (f_in F) _ H). Qed.
Lemma side_inner d : Acts_of d -> inner d.
Proof. intros H. pose proof (up_inner _ _ _ _ (f_plain F) _ H) as I. destruct d; try exact I; destruct I. Qed.
End Side.

(** ** The intermediary *)
Section Relay.
Context {Ld Xd Lu Xu : Type}.
Variables (d : side Ld Xd) (u : nat -> side Lu Xu).
Variable snt : nat -> nat -> Origin nat -> Prop.
Hypothesis Fd : Fair d.
Hypothesis Fu : forall c, Fair (u c).
Hypothesis Sn : forall c j o o', snt c j o -> snt c j o' -> o = o'.
Hypothesis Sh : forall c q j i, s_deeds (u c) (Asked q j) -> snt c j (ClientRequest i) -> exists a, s_deeds d (Asked a i).
Definition Asked_ (i : nat) (a : (Ld + Xd) * nat) : Prop := exists q, a = place q /\ s_deeds d (Asked q i).
Definition Sent_ (c : nat) (a : (Lu + Xu) * nat) (o : Origin nat) : Prop := exists q j, a = place q /\ s_deeds (u c) (Asked q j) /\ snt c j o.
Section Draw.
Variable drew : Xd -> nat -> nat -> Xu -> nat -> Prop.
Definition Given_ (m : (Ld + Xd) * nat) (i : nat) (src : option (nat * ((Lu + Xu) * nat))) : Prop :=
  exists x p q c y p', m = (inr x, p) /\ s_for d x p q /\ s_deeds d (Asked q i) /\ drew x p c y p' /\ src = Some (c, (inr y, p')).
Definition Whole := Whole_run (Parts_of d) (fun c => Parts_of (u c)) Asked_ Sent_ Given_.
Definition All_deeds := Deeds Asked_ Sent_ Given_ (Acts_of d) (fun c => Acts_of (u c)).
Lemma down_ok : Down_side (Parts_of d) Asked_ Sent_ Given_.
Proof.
  constructor.
  - exact (side_plain _ Fd).
  - intros m i src a _ (x & p & q & c & y & p' & -> & F & A & _) An. apply (parts_answers _ _ _ _ (f_in _ Fd)) in An as (x' & p1 & q' & E & -> & F'). injection E as <- <-. rewrite <- (f_for _ Fd _ _ _ _ F F'). now exists q.
  - intros i a a' (q & -> & A) (q' & -> & A'). now rewrite (f_place _ Fd _ _ _ A A').
  - intros c q i j a _ (q1 & -> & A) (q2 & E & A'). apply place_one in E as <-. exact (f_owner _ Fd _ _ _ A A').
  - intros i a c (q & -> & A) H E S. apply parts_says in H as [(c0 & -> & H)|(x & p & n & -> & _)]; [|discriminate E]. apply at_up in E. exact (f_last _ Fd _ _ _ A H E S).
Qed.
Lemma up_ok : Up_side (fun c => Parts_of (u c)) Sent_.
Proof.
  constructor.
  - intros c. exact (side_plain _ (Fu c)).
  - intros c a o o' (q & j & -> & A & S) (q' & j' & E & A' & S'). apply place_one in E as <-. rewrite (f_owner _ (Fu c) _ _ _ A A') in S. exact (Sn _ _ _ _ S S').
  - intros c p q q' A A'. apply (parts_answers _ _ _ _ (f_in _ (Fu c))) in A as (x & n & q0 & -> & -> & F), A' as (x' & n' & q1 & E & -> & F'). injection E as <- <-. now rewrite (f_for _ (Fu c) _ _ _ _ F F').
  - intros c p q A A'. apply (parts_stray _ _ _ _ (f_in _ (Fu c))) in A as (x & n & -> & N). apply (parts_answers _ _ _ _ (f_in _ (Fu c))) in A' as (x' & n' & q1 & E & -> & F'). injection E as <- <-. exact (f_not _ (Fu c) _ _ _ F' N).
  - intros c q o r (q0 & j & -> & _) A. apply (parts_answers _ _ _ _ (f_in _ (Fu c))) in A as (x & n & q1 & E & _). discriminate E.
Qed.
Lemma held_ : Held Asked_ Sent_.
Proof. intros c a i (q & j & -> & A & S). destruct (Sh _ _ _ _ A S) as (b & B). exists (place b), b. auto. Qed.
Theorem whole_iff : (~ Loose_on d) -> (forall c, ~ Loose_on (u c)) -> (Core Whole <-> ~ Desync All_deeds).
Proof.
  intros Nd Nu. symmetry. apply whole_exact; [exact down_ok|exact up_ok|exact held_|exact (side_inner _ Fd)|intros c; exact (side_inner _ (Fu c))| | |intros c p q; apply (side_answers _ (Fu c))|intros c p; apply (side_stray _ (Fu c))|].
  - split; [exact (side_in _ Fd Nd)|exact (side_out _ Fd)].
  - intros c. split; [exact (side_in _ (Fu c) (Nu c))|exact (side_out _ (Fu c))].
  - intros m i s a (x & p & q & c & y & p' & -> & F & _) _. exists (place q). now constructor.
Qed.
Lemma whole_out : Core Whole -> ~ Desync All_deeds.
Proof.
  apply whole_back; [exact down_ok|exact up_ok|exact held_|exact (side_inner _ Fd)|intros c; exact (side_inner _ (Fu c))|exact (side_out _ Fd)|intros c; exact (side_out _ (Fu c))|intros c p q; apply (side_answers _ (Fu c))|intros c p; apply (side_stray _ (Fu c))|].
  intros m i s a (x & p & q & c & y & p' & -> & F & _) _. exists (place q). now constructor.
Qed.

(** An octet made for request [i] of the client is taken from one that was
    made for a request sent for something else, or for none. *)
Definition Misdrawn : Prop := exists x p q i c y p', s_for d x p q /\ s_deeds d (Asked q i) /\ drew x p c y p' /\
  (s_none (u c) y p' \/ exists q' j o, s_for (u c) y p' q' /\ s_deeds (u c) (Asked q' j) /\ snt c j o /\ o <> ClientRequest i).
Theorem all_is : Desync All_deeds <-> Desync (Acts_of d) \/ (exists c, Desync (Acts_of (u c))) \/ Misdrawn.
Proof.
  split.
  - intros D. apply split_ in D as [D|[D|(m & r & a & q' & P & H)]]; [auto|auto|right; right].
    apply (passed_inv _ _ _ _ _ (side_inner _ Fd) (fun c => side_inner _ (Fu c))) in P as (m0 & i & c & p0 & a0 & (x & p & q & c' & y & p' & -> & F & A & Dr & E) & (q1 & -> & A1) & -> & -> & ->). injection E as <- ->.
    exists x, p, q, i, c, y, p'. split; [exact F|]. split; [exact A|]. split; [exact Dr|].
    assert (Md : forall q', All_deeds (Made_at (up_at c (inr y, p')) q') -> exists q2, q' = up_at c (place q2) /\ s_for (u c) y p' q2).
    { intros b M. apply made_up in M as (b1 & -> & M). apply (up_made _ _ _ _ (f_plain _ (Fu c))) in M as (y1 & n & q2 & E & -> & M). injection E as <- <-. now exists q2. }
    destruct H as [(b & M & B & N)|[(M & O)|M]].
    + right. apply Md in M as (q2 & -> & F2). apply (behalf_inv _ _ _ _ _ (side_inner _ Fd) (fun c => side_inner _ (Fu c))) in B as (c1 & q3 & k & b1 & (q4 & j & -> & A4 & S) & (q5 & -> & A5) & E & ->). apply up_same in E as [<- E]. apply place_one in E as <-.
      exists q2, j, (ClientRequest k). repeat split; auto. intros [= ->]. apply N. now rewrite (f_place _ Fd _ _ _ A1 A5).
    + right. apply Md in M as (q2 & -> & F2). apply (own_inv _ _ _ _ _ (side_inner _ Fd) (fun c => side_inner _ (Fu c))) in O as (c1 & q3 & (q4 & j & -> & A4 & S) & E). apply up_same in E as [<- E]. apply place_one in E as <-. exists q2, j, ProxyOwn. repeat split; auto. discriminate.
    + left. apply none_up in M. apply (up_unasked _ _ _ _ (f_plain _ (Fu c))) in M as (y1 & n & E & M). now injection E as <- <-.
  - intros [D|[(c & D)|(x & p & q & i & c & y & p' & F & A & Dr & H)]].
    + refine (map_real _ _ _ _ _ _ _ (side_inner _ Fd) _ D). intros e He. now apply V_down.
    + refine (map_real _ _ _ _ _ _ _ (side_inner _ (Fu c)) _ D). intros e He. exact (V_up _ _ _ (Acts_of d) (fun c => Acts_of (u c)) c _ He).
    + assert (P : All_deeds (Passed (dn_ (inr x, p)) (up_at c (inr y, p')) (dn_ (place q)))) by (refine (V_passed _ _ _ _ _ _ _ _ _ _ _ _); [exists x, p, q, c, y, p'; repeat split; eauto|now exists q]).
      destruct H as [N|(q' & j & o & F' & A' & S & Ne)].
      * right. right. left. exact (DA_passed_none _ _ _ _ P (V_up _ _ _ (Acts_of d) (fun c => Acts_of (u c)) c (Made_unasked (inr y, p')) (A_none _ _ _ _ _ _ N))).
      * pose proof (V_up Asked_ Sent_ Given_ (Acts_of d) (fun c => Acts_of (u c)) c (Made_at (inr y, p') (place q')) (A_for _ _ _ _ _ _ _ F')) as M. right. right. left. destruct o as [|k].
        -- refine (DA_own _ _ _ _ _ P M _). apply V_own. exists q', j. auto.
        -- destruct (Sh _ _ _ _ A' S) as (b & B). refine (DA_passed _ _ _ _ _ (dn_ (place b)) P M _ _); [apply (V_behalf _ _ _ _ _ c (place q') k); [exists q', j; auto|now exists b]|].
           intros E. apply dn_same, place_one in E as ->. apply Ne. f_equal. exact (f_owner _ Fd _ _ _ B A).
Qed.

(** *** With the units that were in no message *)
Local Abbreviation spot_line := (option nat * ((Ld + Xd) + (Lu + Xu)))%type.
Definition Took_w (l : spot_line) (p : nat) (n : option nat * nat) : Prop := match l with
  | (None, inl (inl x)) => fst n = None /\ s_took d x p (snd n) | (Some c, inr (inl y)) => fst n = Some c /\ s_took (u c) y p (snd n) | _ => False end.
Definition Unsent_w (l : spot_line) (p : nat) : Prop := match l with (None, inl (inl x)) => s_unsent d x p | (Some c, inr (inl y)) => s_unsent (u c) y p | _ => False end.
Definition Relay_facts := With_units Whole Took_w Unsent_w.
Definition Relay_desync : Prop := Desync_u All_deeds Took_w Unsent_w.
Lemma took_w_one l p n n' : Took_w l p n -> Took_w l p n' -> n = n'.
Proof. destruct l as [[c|] [[x|x]|[x|x]]]; cbn; try tauto; destruct n as [h n], n' as [h' n']; cbn; intros [-> A] [-> B]; f_equal; [exact (f_one _ (Fu c) _ _ _ _ A B)|exact (f_one _ Fd _ _ _ _ A B)]. Qed.
Lemma loose_split : D_unsourced Took_w Unsent_w <-> Loose_on d \/ exists c, Loose_on (u c).
Proof.
  split.
  - intros ([[c|] [[x|x]|[x|x]]] & p & [h n] & T & U); cbn in T, U; try tauto; destruct T as [_ T]; [right; exists c|left]; exists x, p, n; auto.
  - intros [(x & p & n & T & U)|(c & x & p & n & T & U)]; [exists (None, inl (inl x)), p, (None, n)|exists (Some c, inr (inl x)), p, (Some c, n)]; cbn; auto.
Qed.
Theorem relay_is : Relay_desync <-> Desync_on d \/ (exists c, Desync_on (u c)) \/ Misdrawn.
Proof.
  unfold Relay_desync. rewrite desync_u_is, all_is, loose_split, (side_desync _ Fd). split.
  - intros [[D|[(c & D)|D]]|[D|(c & D)]]; auto; right; left; exists c; apply (side_desync _ (Fu c)); auto.
  - intros [[D|D]|[(c & D)|D]]; auto. apply (side_desync _ (Fu c)) in D as [D|D]; [left; right; left; eauto|right; right; eauto].
Qed.
Theorem relay_exact : Core Relay_facts <-> ~ Relay_desync.
Proof.
  split.
  - intros C D. apply desync_u_is in D as [D|D].
    + refine (whole_out _ D). apply (re_core inl left_inj). exact (core_less _ _ (U_old _ _ _) C).
    + exact (breach_out _ (proj2 (units_breach _ _ _ took_w_one) (or_intror D)) C).
  - intros N. assert (Nl : ~ D_unsourced Took_w Unsent_w) by (intros D; apply N, desync_u_is; now right).
    refine (proj2 (units_core _ _ _ _ took_w_one _) N). apply whole_iff; [intros D|intros c D]; apply Nl, loose_split; eauto.
Qed.

(** ** From end to end *)
Theorem chain_right x p n c y p' q' j o : ~ Relay_desync -> s_takes d x p n -> drew x p c y p' -> s_for (u c) y p' q' -> s_deeds (u c) (Asked q' j) -> snt c j o -> o = ClientRequest n.
Proof.
  intros N T Dr F A S. assert (Nd : ~ Desync_on d) by (intros D; apply N, relay_is; auto). rewrite (side_desync _ Fd) in Nd. unfold Acts_of in Nd. rewrite (acts_desync _ _ _ _ (f_plain _ Fd)) in Nd.
  destruct (f_cause _ Fd ltac:(tauto) _ _ _ T) as [(q & Fq)|Z]; [|destruct Nd; left; right; exists x, p, n; auto].
  destruct (f_req _ Fd _ _ _ Fq) as (i & Ai & _). destruct (Nat.eq_dec i n) as [->|Ne]; [|destruct Nd; left; right; exists x, p, n; split; [exact T|right; exists q, i; auto]].
  assert (Q : o = ClientRequest n \/ o <> ClientRequest n) by (destruct o as [|k]; [right; discriminate|destruct (Nat.eq_dec k n) as [->|K]; [now left|right; congruence]]). destruct Q as [Q|Q]; [exact Q|]. destruct N. apply relay_is. right. right. exists x, p, q, n, c, y, p'. repeat split; auto. right. exists q', j, o. auto.
Qed.
(** Nor is it from a response that is known to be made for none.  That a
    source is on record does not follow. *)
Theorem chain_there x p n c y p' : ~ Relay_desync -> s_takes d x p n -> drew x p c y p' -> ~ s_none (u c) y p'.
Proof.
  intros N T Dr Z. assert (Nd : ~ Desync_on d) by (intros D; apply N, relay_is; auto). rewrite (side_desync _ Fd) in Nd. unfold Acts_of in Nd. rewrite (acts_desync _ _ _ _ (f_plain _ Fd)) in Nd.
  destruct (f_cause _ Fd ltac:(tauto) _ _ _ T) as [(q & Fq)|Z0]; [|destruct Nd; left; right; exists x, p, n; auto].
  destruct (f_req _ Fd _ _ _ Fq) as (i & Ai & _). apply N, relay_is. right. right. exists x, p, q, i, c, y, p'. auto.
Qed.
Theorem detour_seen x p n q i : s_takes d x p n -> s_for d x p q -> s_deeds d (Asked q i) -> i <> n -> Relay_desync.
Proof. intros T F A N. apply relay_is. left. apply (side_desync _ Fd). left. apply (acts_desync _ _ _ _ (f_plain _ Fd)). right. exists x, p, n. split; [exact T|]. right. exists q, i. auto. Qed.
(** What the implementation of an intermediary has to show, besides that
    nothing is wrong on any one connection. *)
Definition Links : Prop := forall x p q i c y p', s_for d x p q -> s_deeds d (Asked q i) -> drew x p c y p' -> exists q' j, s_for (u c) y p' q' /\ s_deeds (u c) (Asked q' j) /\ snt c j (ClientRequest i).
Theorem links_right : Links -> ~ Desync_on d -> (forall c, ~ Desync_on (u c)) -> ~ Relay_desync.
Proof.
  intros K Nd Nu D. apply relay_is in D as [D|[(c & D)|(x & p & q & i & c & y & p' & F & A & Dr & H)]]; [auto|exact (Nu _ D)|]. destruct (K _ _ _ _ _ _ _ F A Dr) as (q' & j & F' & A' & S). destruct H as [N|(q1 & j1 & o & F1 & A1 & S1 & Ne)]; [exact (f_not _ (Fu c) _ _ _ F' N)|].
  pose proof (f_for _ (Fu c) _ _ _ _ F' F1) as <-. rewrite <- (f_owner _ (Fu c) _ _ _ A' A1) in S1. exact (Ne (Sn _ _ _ _ S1 S)).
Qed.
End Draw.

(** ** A right to serve another request *)
Section Right_to.
Variable drew : Xd -> nat -> nat -> Xu -> nat -> Prop.
(** What is on [c] at [p'] may serve request [i] of the client: it was
    stored and may be used again, or one request was sent for several. *)
Variable May : nat -> Xu -> nat -> nat -> Prop.
Definition May_at (r : (option nat * ((Ld + Xd) + (Lu + Xu))) * nat) (a : (option nat * ((Ld + Xd) + (Lu + Xu))) * nat) : Prop :=
  exists c y p' q i, r = up_at c (inr y, p') /\ a = dn_ (place q) /\ s_deeds d (Asked q i) /\ May c y p' i.
(** Octets that are taken without that right. *)
Definition no_right (x : Xd) (p c : nat) (y : Xu) (p' : nat) : Prop := drew x p c y p' /\ forall q i, s_for d x p q -> s_deeds d (Asked q i) -> ~ May c y p' i.
Lemma deeds_less e : All_deeds no_right e -> All_deeds drew e.
Proof.
  intros H. destruct H as [e H|c e H|m i c p a G A|c q i a S A|c q S]; [now apply V_down|exact (V_up _ _ _ (Acts_of d) (fun c => Acts_of (u c)) c _ H)| |now apply (V_behalf _ _ _ _ _ c q i a)|now apply V_own].
  destruct G as (x & p0 & q & c0 & y & p' & -> & F & Aq & [Dr _] & E). apply (V_passed _ _ _ _ _ _ i _ _ _); [exists x, p0, q, c0, y, p'; auto|exact A].
Qed.
Lemma passed_right m r a : All_deeds no_right (Passed m r a) <-> All_deeds drew (Passed m r a) /\ ~ May_at r a.
Proof.
  split.
  - intros H. split; [exact (deeds_less _ H)|]. intros (c1 & y1 & p1 & q1 & i1 & Er & Ea & A1 & M).
    apply (passed_inv _ _ _ _ _ (side_inner _ Fd) (fun c => side_inner _ (Fu c))) in H as (m0 & i & c & p0 & a0 & (x & p & q & c' & y & p' & -> & F & A & [Dr N] & E) & (q2 & -> & A2) & -> & -> & ->). injection E as <- ->.
    apply up_same in Er as [<- Er]. injection Er as <- <-. apply dn_same, place_one in Ea as <-. rewrite (f_owner _ Fd _ _ _ A1 A2) in M. exact (N _ _ F A M).
  - intros [H N]. pose proof H as H0. apply (passed_inv _ _ _ _ _ (side_inner _ Fd) (fun c => side_inner _ (Fu c))) in H as (m0 & i & c & p0 & a0 & (x & p & q & c' & y & p' & -> & F & A & Dr & E) & (q2 & -> & A2) & -> & -> & ->). injection E as <- ->.
    apply (V_passed _ _ _ _ _ _ i _ _ _); [|now exists q2]. exists x, p, q, c, y, p'. repeat split; auto. intros q3 i3 F3 A3 M. rewrite <- (f_for _ Fd _ _ _ _ F F3) in A3. rewrite (f_owner _ Fd _ _ _ A3 A) in M. apply N. exists c, y, p', q2, i. auto.
Qed.
Lemma other_same e : match e with Passed _ _ _ => False | _ => True end -> (All_deeds no_right e <-> All_deeds drew e).
Proof.
  intros Ne. split; [apply deeds_less|]. intros H. destruct H as [e H|c e H|m i c p a G A|c q i a S A|c q S]; [now apply V_down|exact (V_up _ _ _ (Acts_of d) (fun c => Acts_of (u c)) c _ H)|destruct Ne|now apply (V_behalf _ _ _ _ _ c q i a)|now apply V_own].
Qed.
Lemma own_ways (E E' : deed (option nat * ((Ld + Xd) + (Lu + Xu))) -> Prop) : (forall e, match e with Passed _ _ _ => False | _ => True end -> E e -> E' e) -> D_message E \/ D_consumption E \/ D_state E -> D_message E' \/ D_consumption E' \/ D_state E'.
Proof.
  intros H [D|[D|D]].
  - left. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; pose proof (H (Put _ _ _ _) I O) as O'; pose proof (H (Got _ _ _ _) I G) as G'.
    + exact (DM_inside _ _ _ _ _ _ _ _ O' G' M).
    + exact (DM_across _ _ _ _ _ _ _ _ O' G' M1 M2).
    + exact (DM_short _ _ _ _ _ _ O' G' M).
    + exact (DM_long _ _ _ _ _ _ O' G' M).
    + exact (DM_cut _ _ _ _ _ O' G' M).
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & A & B & C & D & U & N). exists l, a, z, e, p, q, n, n'. split; [exact (H (Put _ _ _ _) I A)|]. split; [exact B|]. split; [exact (H (Made_at _ _) I C)|]. split; [exact (H (Asked _ _) I D)|]. split; [exact (H (Used _ _) I U)|exact N].
  - right. right. destruct D as (m & x & y & A & B & N). exists m, x, y. split; [exact (H (Then_ _ _ _) I A)|]. split; [exact (H (Then_ _ _ _) I B)|exact N].
Qed.
Theorem lent_same : Desync_ May_at (All_deeds drew) <-> Desync (All_deeds no_right).
Proof.
  assert (O1 : forall e, match e with Passed _ _ _ => False | _ => True end -> All_deeds drew e -> All_deeds no_right e) by (intros e H; apply (other_same _ H)).
  assert (O2 : forall e, match e with Passed _ _ _ => False | _ => True end -> All_deeds no_right e -> All_deeds drew e) by (intros e H; apply (other_same _ H)).
  split.
  - intros [D|[D|[D|D]]]; try (destruct (own_ways _ _ O1 ltac:(eauto)) as [K|[K|K]]; unfold Desync; auto; fail). right. right. left.
    destruct D as [m q n n' A B C N|l a z e p n A L B C|m r q q' q0 P M B N Y|m r q q' P M O Y|m r q P M Y].
    + exact (DA_other _ _ _ _ _ (O1 (Made_at _ _) I A) (O1 (Asked _ _) I B) (O1 (Used _ _) I C) N).
    + exact (DA_none _ _ _ _ _ _ _ (O1 (Put _ _ _ _) I A) L (O1 (Made_unasked _) I B) (O1 (Used _ _) I C)).
    + exact (DA_passed _ _ _ _ _ _ (proj2 (passed_right _ _ _) (conj P Y)) (O1 (Made_at _ _) I M) (O1 (Behalf _ _) I B) N).
    + exact (DA_own _ _ _ _ _ (proj2 (passed_right _ _ _) (conj P Y)) (O1 (Made_at _ _) I M) (O1 (Own_ask _) I O)).
    + exact (DA_passed_none _ _ _ _ (proj2 (passed_right _ _ _) (conj P Y)) (O1 (Made_unasked _) I M)).
  - intros [D|[D|[D|D]]]; try (destruct (own_ways _ _ O2 ltac:(eauto)) as [K|[K|K]]; unfold Desync_; auto; fail). right. right. left.
    destruct D as [m q n n' A B C N|l a z e p n A L B C|m r q q' q0 P M B N|m r q q' P M O|m r q P M]; try (apply passed_right in P as [P Y]).
    + exact (DL_other _ _ _ _ _ _ (O2 (Made_at _ _) I A) (O2 (Asked _ _) I B) (O2 (Used _ _) I C) N).
    + exact (DL_none _ _ _ _ _ _ _ _ (O2 (Put _ _ _ _) I A) L (O2 (Made_unasked _) I B) (O2 (Used _ _) I C)).
    + exact (DL_passed _ _ _ _ _ _ _ P (O2 (Made_at _ _) I M) (O2 (Behalf _ _) I B) N Y).
    + exact (DL_own _ _ _ _ _ _ P (O2 (Made_at _ _) I M) (O2 (Own_ask _) I O) Y).
    + exact (DL_passed_none _ _ _ _ _ P (O2 (Made_unasked _) I M) Y).
Qed.
(** Taken with the right, nothing is wrong; without it, it is what it was. *)
Corollary lent_is : Desync_ May_at (All_deeds drew) <-> Desync (Acts_of d) \/ (exists c, Desync (Acts_of (u c))) \/ Misdrawn no_right.
Proof. rewrite lent_same. apply all_is. Qed.
End Right_to.

(** ** By the start of each response *)
Section Starts.
Variable drew : Xd -> nat -> nat -> Xu -> nat -> Prop.
(** Octet [p] is of the response that begins at [a]. *)
Variable of_rsp : Xd -> nat -> nat -> Prop.
Definition at_start (x : Xd) (p c : nat) (y : Xu) (p' : nat) : Prop := of_rsp x p p /\ drew x p c y p'.
Theorem from_starts : Misdrawn at_start -> Misdrawn drew.
Proof. intros (x & p & q & i & c & y & p' & F & A & [_ Dr] & H). exists x, p, q, i, c, y, p'. auto. Qed.
(** Each octet is taken from what was made for the same request as what
    its first octet was taken from, and is given out for the same. *)
Definition One_piece : Prop := forall x p c y p' q, drew x p c y p' -> s_for d x p q -> exists a y0 p0, of_rsp x p a /\ of_rsp x a a /\ s_for d x a q /\ drew x a c y0 p0 /\
  (s_none (u c) y p' -> s_none (u c) y0 p0) /\ forall q', s_for (u c) y p' q' -> s_for (u c) y0 p0 q'.
Theorem starts_enough : One_piece -> (Misdrawn drew <-> Misdrawn at_start).
Proof.
  intros O. split; [|exact from_starts]. intros (x & p & q & i & c & y & p' & F & A & Dr & H). destruct (O _ _ _ _ _ _ Dr F) as (a & y0 & p0 & _ & Oa & Fa & Da & Hn & Hf).
  exists x, a, q, i, c, y0, p0. split; [exact Fa|]. split; [exact A|]. split; [split; assumption|]. destruct H as [N|(q' & j & o & F' & R)]; [left; auto|right; exists q', j, o; split; [auto|exact R]].
Qed.
End Starts.
End Relay.
