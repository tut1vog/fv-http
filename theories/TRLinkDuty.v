(** * SD-2.1-C (file TRLinkDuty): what an implementation has to show
      (SD21-33)

    The verdict of [TRLink] is about what is on record.  This file says
    what a proof about programs has to give for it, for any pair of
    versions, and how little of it has to be per octet.

    - [Duties], [duties_exact], [duties_source]: three things, of which
      the first two are of each connection by itself; together they are
      exactly the absence of a desync;
    - [Span], [spans_enough]: the third, by pieces.  A response towards the
      client may be written down as pieces, each with one origin upstream.
      It is enough that the pieces leave nothing out, and that the part of
      the response upstream which a piece is from is of one request.  One
      piece for the whole response is allowed, if that is shown of it;
    - [lent_is_on]: with a right to serve another request.  The right
      ([May]) is given by whoever has it to give, such as the rules of a
      cache.  It is not read off what was delivered. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink.
Import ListNotations.
Set Default Goal Selector "!".

Section Duty.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Variable t : list (jev a b).
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
Local Abbreviation D := (g_side a (dn a b t)).
Local Abbreviation U := (fun c => g_side b (ups a b c t)).
(** Each octet that is used was made for the request it is used for. *)
Definition Used_right {L X} (s : side L X) : Prop := forall x p n, s_takes s x p n -> ~ s_none s x p /\ forall q j, s_for s x p q -> s_deeds s (Asked q j) -> j = n.
Definition Quiet_on {L X} (s : side L X) : Prop := ~ Desync (s_deeds s) /\ ~ Loose_on s.
(** What is written for request [i] is of responses made upstream for
    requests that were sent for [i]. *)
Definition Drawn_right : Prop := forall x p q i c y p', s_for D x p q -> s_deeds D (Asked q i) -> drew_ a b t x p c y p' ->
  ~ s_none (U c) y p' /\ forall q' j o, s_for (U c) y p' q' -> s_deeds (U c) (Asked q' j) -> snt_ a b t c j o -> o = ClientRequest i.
Record Duties : Prop := {
  du_wire : Quiet_on D /\ forall c, Quiet_on (U c);       (* the messages, without any source *)
  du_used : Used_right D /\ forall c, Used_right (U c);   (* the client, and the intermediary towards the servers *)
  du_drawn : Drawn_right }.                               (* the intermediary, inside *)
Lemma side_right {L X} (s : side L X) : Fair s -> Quiet_on s /\ Used_right s <-> ~ Desync_on s.
Proof.
  intros F. rewrite (side_desync _ F). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ F)). split.
  - intros [[Q1 Q2] W] [[H|(x & p & n & T & H)]|H]; [exact (Q1 H)| |exact (Q2 H)]. destruct (W _ _ _ T) as [N E]. destruct H as [Z|(q & j & Fo & A & Ne)]; [exact (N Z)|exact (Ne (E _ _ Fo A))].
  - intros N. split; [split; tauto|]. intros x p n T. split; [intros Z; apply N; left; right; exists x, p, n; auto|]. intros q j Fo A. destruct (Nat.eq_dec j n) as [E|Ne]; [exact E|]. destruct N. left. right. exists x, p, n. split; [exact T|]. right. now exists q, j.
Qed.
Lemma origin_dec (o o' : Origin nat) : {o = o'} + {o <> o'}. Proof. decide equality. apply Nat.eq_dec. Qed.
Lemma drawn_is : Drawn_right <-> ~ Misdrawn D U (snt_ a b t) (drew_ a b t).
Proof.
  split.
  - intros W (x & p & q & i & c & y & p' & F & A & Dr & H). destruct (W _ _ _ _ _ _ _ F A Dr) as [N E]. destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [exact (N Z)|exact (Ne (E _ _ _ F' A' S))].
  - intros N x p q i c y p' F A Dr. split; [intros Z; apply N; exists x, p, q, i, c, y, p'; auto|]. intros q' j o F' A' S. destruct (origin_dec o (ClientRequest i)) as [E|Ne]; [exact E|]. destruct N. exists x, p, q, i, c, y, p'. repeat split; auto. right. now exists q', j, o.
Qed.
Theorem duties_exact : Duties <-> ~ Link_desync a b t.
Proof.
  pose proof (fair_dn a b La t R G) as Fd. pose proof (fair_up a b Lb t R G) as Fu. rewrite (link_is a b La Lb t R G). split.
  - intros [[Q Q'] [W W'] Dw] [H|[(c & H)|H]]; [exact (proj1 (side_right _ Fd) (conj Q W) H)|exact (proj1 (side_right _ (Fu c)) (conj (Q' c) (W' c)) H)|exact (proj1 drawn_is Dw H)].
  - intros N. destruct (proj2 (side_right _ Fd) (fun H => N (or_introl H))) as [Q W]. assert (X : forall c, Quiet_on (U c) /\ Used_right (U c)) by (intros c; apply (side_right _ (Fu c)); intros H; apply N; right; left; now exists c).
    constructor; [split; [exact Q|intros c; exact (proj1 (X c))]|split; [exact W|intros c; exact (proj2 (X c))]|]. apply drawn_is. intros H. apply N. now right; right.
Qed.
(** With all on record, the source is there too, and it is the right one. *)
Theorem duties_source : On_record a b t -> Duties -> forall x p n, s_takes D x p n -> exists l, Rec_of a b t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (U c) y p' q' /\ s_deeds (U c) (Asked q' j) /\ snt_ a b t c j (ClientRequest n).
Proof. intros O Du x p n T. exact (link_source a b La Lb t R G x p n O (proj1 duties_exact Du) T). Qed.

(** ** By pieces *)
(** Octets [sp_a .. sp_z] of [sp_x] towards the client are written for the
    request [sp_i]; [Some (c, y, a', z', j)]: all of them are from octets
    [a' .. z'] of [y] on connection [c], a response there to request [j]. *)
Record Span := { sp_x : g_X a; sp_a : nat; sp_z : nat; sp_i : nat; sp_from : option (nat * g_X b * nat * nat * nat) }.
Record Span_right (s : Span) : Prop := {
  sr_for : forall p q i, sp_a s <= p < sp_z s -> s_for D (sp_x s) p q -> s_deeds D (Asked q i) -> i = sp_i s;
  sr_from : forall p c y p', sp_a s <= p < sp_z s -> drew_ a b t (sp_x s) p c y p' -> exists a' z' j, sp_from s = Some (c, y, a', z', j) /\ a' <= p' < z';
  sr_one : forall c y a' z' j, sp_from s = Some (c, y, a', z', j) -> (forall p', a' <= p' < z' -> ~ s_none (U c) y p' /\ forall q k, s_for (U c) y p' q -> s_deeds (U c) (Asked q k) -> k = j) /\ forall o, snt_ a b t c j o -> o = ClientRequest (sp_i s) }.
Definition Cover (l : list Span) : Prop := forall x p, Is_made D x p -> exists s, In s l /\ sp_x s = x /\ sp_a s <= p < sp_z s.
Theorem spans_enough l : Cover l -> (forall s, In s l -> Span_right s) -> Drawn_right.
Proof.
  intros Co Ri x p q i c y p' F A Dr. destruct (Co x p (or_introl (ex_intro _ q F))) as (s & I & <- & L). destruct (Ri s I) as [S1 S2 S3]. rewrite (S1 _ _ _ L F A). destruct (S2 _ _ _ _ L Dr) as (a' & z' & j & E & L'). destruct (S3 _ _ _ _ _ E) as [One To]. destruct (One _ L') as [N K].
  split; [exact N|]. intros q' k o F' A' S. rewrite (K _ _ F' A') in S. exact (To _ S).
Qed.

(** ** With a right to serve another request *)
Section Lent.
Variable May : nat -> g_X b -> nat -> nat -> Prop.
Theorem lent_is_on : Desync_ (May_at D May) (All_deeds D U (snt_ a b t) (drew_ a b t)) <->
  Desync (Acts_of D) \/ (exists c, Desync (Acts_of (U c))) \/ Misdrawn D U (snt_ a b t) (no_right D (drew_ a b t) May).
Proof. exact (lent_is _ _ _ (fair_dn a b La t R G) (fair_up a b Lb t R G) (fun c q j i => sent_for_asked a b La t c q j i R) _ May). Qed.
End Lent.
End Duty.
