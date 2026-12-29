(** * SD-2.0-X-A: [Life], and why it is not of the core

    [Life] says that after the last response to a request, by one party
    on one line, nothing more is taken for a response to it.

    It was a clause of the core.  By the ruling on #982 it is so no more.
    - [less_core]: where it follows from [k_line], the core with it says
      the same as the core ([less_order], [less2], [less3]);
    - on a connection of HTTP/1.1 it holds under all rules
      ([TRNeed.life_always]), in whichever order the server answers
      ([life_order]): the client is done with a request once;
    - on a connection of HTTP/2 and on one of HTTP/3 it follows from
      [k_line], of any list of events, an execution or not ([life2],
      [life3]).  There it is not the protocol that says so: a stream has
      one exchange, and what comes after its final header section is read
      as the rest of the same message;
    - with an intermediary it is asked of each connection by itself, so
      it holds if it holds there ([life_joined], [life_whole]);
    - [twice_life]: of facts that need not be of any execution it does not
      follow: two last responses to one request, both sides agreeing on
      everything else.

    So in all these executions nothing is lost without it.  [life3] asks that no frame the
    client has read is empty ([Read_some]), which holds where both ends
    read what was written ([life3_sound]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXH2Wire HFXH2Msg HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXH3Life TRStreams TRGate TRCommon TRHop TRVia2 TRConn3 TRCross TRHistPart HXReply HXPledge HXOrder TRHistOrder TRNeed.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** With it and without *)
Section Less.
Context {E L : Type}.
Variable P : @fact E L -> Prop.
Definition Core_less : Prop := P_line P /\ P_answer P /\ P_cross P /\ P_stray P /\ P_out P.
Theorem less_is : Core P <-> Core_less.
Proof. rewrite core_parts. unfold Core_less, Others. reflexivity. Qed.
Theorem less_core : (P_line P -> P_life P) -> (Core_six P <-> Core P).
Proof. intros F. apply six_five. intros C. exact (F (k_line _ C)). Qed.
End Less.

(** ** HTTP/1.1, in any order of answers *)
Theorem life_order hd g o c d t x : ORun hd g o c d t x -> P_life (Wire (wire t)) /\ P_life (Sourced t).
Proof.
  intros R. pose proof (life_always _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R)))) as F. split; [exact F|].
  intros c0 d0 y. rewrite !sourced_says. apply F.
Qed.

Corollary less_order hd g o c d t x : ORun hd g o c d t x -> (Core_six (Wire (wire t)) <-> Core (Wire (wire t))) /\ (Core_six (Sourced t) <-> Core (Sourced t)).
Proof. intros R. destruct (life_order _ _ _ _ _ _ _ R) as [A B]. split; apply less_core; auto. Qed.

(** ** HTTP/2 *)
(** Before a message that is not the first there are only interim ones,
    each of one unit. *)
Lemma spans_before ans us : forall a f z l h p, In (f, z, l, h) (spans ans a us) -> a <= p < f -> In (p, S p, false, true) (spans ans a us).
Proof.
  induction us as [|u us IH]; intros a f z l h p; [intros []|]. cbn [spans]. destruct (_ && _).
  - intros [[= <- _ _ _]|I] L; [lia|]. destruct (Nat.eq_dec p a) as [->|N]; [now left|]. right. apply (IH _ _ _ _ _ _ I). lia.
  - intros [[= <- _ _ _]|[]] L. lia.
Qed.
(** Every claim of a stream is of a list of units, and so are the claims
    for all that comes before it. *)
Lemma streams_span t c : Streams t (Says c) -> exists up i a, c_line c = (i, up) /\ c_from c = a /\ a < c_to c /\ forall p, p < a -> exists d, Streams t (Says d) /\ c_line d = (i, up) /\ c_from d = p /\ c_to d = S p /\ c_last d = false.
Proof.
  intros H. inversion H as [up i v w f z l h E I|up i v w f z l h E I|up i f z l O I|]; subst; exists up, i, f; cbn; (split; [reflexivity|]); (split; [reflexivity|]); (split; [apply spans_low in I; lia|]); intros p L;
    pose proof (spans_before _ _ _ _ _ _ _ p I ltac:(lia)) as J.
  - eexists. split; [exact (T_said _ _ _ _ _ _ _ _ _ E J)|]. auto.
  - eexists. split; [exact (T_kept _ _ _ _ _ _ _ _ _ E J)|]. auto.
  - eexists. split; [exact (T_said _ _ _ _ [] _ _ _ _ (eq_sym (app_nil_r _)) J)|]. auto.
Qed.
Lemma streams_life t : P_line (Streams t) -> P_life (Streams t).
Proof.
  intros A c d x Pc Pd _ _ El Sc Sd La. destruct (Nat.le_gt_cases (c_from d) (c_from c)) as [Q|Q]; [exact Q|exfalso].
  destruct (streams_span _ _ Pd) as (up & i & a & Ld & <- & _ & B). destruct (B _ Q) as (e & Pe & Le & Fe & Te & Ne).
  destruct (A c e Pc Pe) as (_ & _ & N & _); [split; [congruence|unfold Some_unit in Sc; lia]|]. congruence.
Qed.
Theorem life2 t : P_line (Conn2 t) -> P_life (Conn2 t).
Proof.
  intros A. assert (L : P_life (Re inl (Streams t) : @fact nat line2 -> Prop)).
  { intros c d x Pc Pd Wc Wd El Sc Sd La. apply re_says_ in Pc as (c0 & -> & Pc), Pd as (d0 & -> & Pd). cbn in El. injection El as El. refine (streams_life t _ _ _ x Pc Pd Wc Wd El Sc Sd La).
    intros c1 d1 P1 P2 M. exact (A (re_claim inl c1) (re_claim inl d1) (C_stream _ _ (R_says inl _ _ P1)) (C_stream _ _ (R_says inl _ _ P2)) (conj (f_equal inl (proj1 M)) (proj2 M))). }
  intros c d x Hc Hd Wc Wd El Sc Sd La. destruct (one_line _ _ _ Hc Wc La) as (up & E).
  assert (Sp : forall c, Conn2 t (Says c) -> (exists a, c_line c = inl a) -> Re inl (Streams t) (Says c)) by (intros c1 H (a & E1); inversion H; subst; [assumption|discriminate E1|discriminate E1]).
  apply (L c d x); auto; apply Sp; auto; [eauto|]. rewrite <- El. eauto.
Qed.

Corollary less2 t : Core_six (Conn2 t) <-> Core (Conn2 t).
Proof. apply less_core, life2. Qed.

(** ** HTTP/3 *)
Lemma spans3_low e x a n d l : forall f z la h, In (f, z, la, h) (spans3 e x (place a n d l)) -> a <= f.
Proof.
  intros f z la h I. destruct (spans_at _ _ _ _ _ _ _ I) as (z' & p & J). destruct (place_at _ _ _ _ _ _ _ J) as (l1 & txt & u & l2 & _ & _ & ->). lia.
Qed.
(** Two readings of the first frames there, as far as each had come and
    each with what it decoded: what the one has for the last message, the
    other, if it has one that begins later, has for an interim one. *)
Lemma spans3_before d1 d2 e1 e2 l : (forall x, In x l -> fst x <> []) -> forall k1 k2 a n f z h f' z' la h',
  In (f, z, true, h) (spans3 e1 0 (place a n d1 (firstn k1 l))) -> In (f', z', la, h') (spans3 e2 0 (place a n d2 (firstn k2 l))) -> f < f' ->
  exists z0, f < z0 /\ In (f, z0, false, true) (spans3 e2 0 (place a n d2 (firstn k2 l))).
Proof.
  induction l as [|[txt u] l IH]; intros Ne k1 k2 a n f z h f' z' la h' I J L; [rewrite firstn_nil in I; destruct I|]. destruct k1 as [|k1]; [destruct I|]. destruct k2 as [|k2]; [destruct J|].
  assert (Ne' : forall x, In x l -> fst x <> []) by (intros x X; apply Ne; now right). assert (T : 0 < len txt) by (pose proof (Ne (txt, u) (or_introl eq_refl)) as X; destruct txt; [now destruct X|cbn; lia]).
  cbn [firstn place] in *. destruct u as [f0| | |]; try exact (IH Ne' _ _ _ _ _ _ _ _ _ _ _ I J L). destruct f0; try exact (IH Ne' _ _ _ _ _ _ _ _ _ _ _ I J L).
  all: cbn [spans3] in *.
  all: try (destruct (d2 n) as [g2|]; [|destruct J]; destruct (HFXH2Front.interim_fields g2) eqn:F2; [|destruct J as [[= <- _ _ _]|[]]]).
  all: try (destruct (d1 n) as [g1|]; [|destruct I]; destruct (HFXH2Front.interim_fields g1) eqn:F1).
  all: try (destruct I as [[= <- _ _]|[]]).
  all: try (destruct I as [[=]|I]).
  all: try (destruct J as [[= <- _ _ _]|J]).
  all: try (match goal with H : In _ (spans3 _ _ (place _ _ _ _)) |- _ => pose proof (spans3_low _ _ _ _ _ _ _ _ _ _ H) end; lia).
  all: try lia.
  all: try (now destruct J).
  - destruct (IH Ne' _ _ _ _ _ _ _ _ _ _ _ I J L) as (z0 & Z & K). exists z0. split; [exact Z|now right].
  - eexists. split; [|now left]. lia.
Qed.
Lemma heard_front who i t t1 t2 : t = t1 ++ t2 -> heard who i (xs t1) = firstn (len (heard who i (xs t1))) (heard who i (xs t)).
Proof. intros ->. rewrite xs_app, heard_app, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity. Qed.
(** Only the client names the exchange, and on the way of the responses it
    only reads. *)
Lemma names3 t c x : Conn3 t (Says c) -> c_who c = Some x -> c_line c = (x, true) /\ c_from c = 0 \/
  exists t1 t2 d e m, is_req x /\ t = t1 ++ t2 /\ Decodes AtClient x (xs t) d /\ c = claim3 true x false m /\ In m (spans3 e 0 (place 0 0 d (heard AtClient x (xs t1)))) /\
    forall m', In m' (spans3 e 0 (place 0 0 d (heard AtClient x (xs t1)))) -> Conn3 t (Says (claim3 true x false m')).
Proof.
  assert (Z : forall e y l f z la h, In (f, z, la, h) (TRConn3.msgs true e y l) -> f = 0) by (intros e y [|[[a z0] p] l] f z la h; [intros []|intros [[= <- _ _ _]|[]]; reflexivity]).
  intros H W. inversion H as [up i t1 t2 m Q E I|up i t1 t2 m Q E I|up i t1 t2 f z Q E N I|up i t1 t2 d m Q E D I|up i t1 t2 d m Q E D I| |]; subst c;
    try destruct m as [[[f0 z0] l0] h0]; destruct up; cbn in W; try discriminate W; injection W as <-; try (left; split; [reflexivity|exact (Z _ _ _ _ _ _ _ I)]); right.
  - exists t1, t2, d, false, (f0, z0, l0, h0). split; [exact Q|]. split; [exact E|]. split; [exact D|]. split; [reflexivity|]. split; [exact I|]. intros m' I'. exact (N_read t false i t1 t2 d m' Q E D I').
  - exists t1, (CDone AtClient i :: t2), d, true, (f0, z0, l0, h0). split; [exact Q|]. split; [exact E|]. split; [exact D|]. split; [reflexivity|]. split; [exact I|]. intros m' I'. exact (N_done t false i t1 t2 d m' Q E D I').
Qed.
(** What the client has read is not empty. *)
Definition Read_some (t : list cev) : Prop := forall i x, In x (heard AtClient i (xs t)) -> fst x <> [].
Theorem life3 t : Read_some t -> P_line (Conn3 t) -> P_life (Conn3 t).
Proof.
  intros Ne A c d x Pc Pd Wc Wd El Sc Sd La. destruct (Nat.le_gt_cases (c_from d) (c_from c)) as [Q|Q]; [exact Q|exfalso].
  destruct (names3 _ _ _ Pc Wc) as [[L1 F1]|(t1 & t2 & d1 & e1 & m1 & _ & E1 & D1 & -> & I1 & _)]; destruct (names3 _ _ _ Pd Wd) as [[L2 F2]|(u1 & u2 & d2 & e2 & m2 & _ & E2 & D2 & -> & I2 & B)]; try lia.
  - rewrite F1 in Q. destruct m2 as [[[f2 z2] l2] h2]. rewrite L1 in El. discriminate El.
  - destruct m1 as [[[f1 z1] l1] h1], m2 as [[[f2 z2] l2] h2]. unfold Some_unit in *. cbn in La, Sc, Q. subst l1. rewrite (heard_front _ _ _ _ _ E1) in I1. rewrite (heard_front _ _ _ _ _ E2) in I2.
    destruct (spans3_before d1 d2 e1 e2 _ (Ne x) _ _ _ _ _ _ _ _ _ _ _ I1 I2 Q) as (z0 & Z & K). rewrite <- (heard_front _ _ _ _ _ E2) in K. specialize (B _ K).
    destruct (A _ _ Pc B) as (_ & _ & N & _); [split; [reflexivity|cbn; lia]|]. discriminate N.
Qed.

(** So it is where both ends read what was written ([Sound3], the premise
    of [conn3_core] and of [exact3]). *)
Lemma sound_read t : (forall w, Sound3 w (xs t)) -> Read_some t.
Proof.
  intros Sd i x I. destruct (Sd AtServer) as [[C _] Ne]. pose proof (C i) as F. cbn in F. rewrite F in I. apply (Ne i). rewrite <- (firstn_skipn (len (heard AtClient i (xs t))) (said AtServer i (xs t))). apply in_or_app. now left.
Qed.
Corollary life3_sound t : (forall w, Sound3 w (xs t)) -> P_line (Conn3 t) -> P_life (Conn3 t).
Proof. intros Sd. exact (life3 t (sound_read t Sd)). Qed.

Corollary less3 t : Read_some t -> (Core_six (Conn3 t) <-> Core (Conn3 t)).
Proof. intros Ne. apply less_core. exact (life3 t Ne). Qed.

(** ** Several connections *)
Theorem life_joined {H E L : Type} (P : H -> @fact E L -> Prop) (R : @fact (H * E) (H * L) -> Prop) : (forall h, P_life (P h)) -> P_life (Joined P R).
Proof.
  intros F c d x Jc Jd Wc Wd El Sc Sd La. apply join_says in Jc as (h & c0 & Pc & ->). apply join_says in Jd as (h' & d0 & Pd & ->). cbn in El. injection El as <- El. apply who_on in Wc as (x0 & -> & Wc). apply who_on in Wd as (y0 & [= <-] & Wd). exact (F h _ _ _ Pc Pd Wc Wd El Sc Sd La).
Qed.
Lemma life_re {E L L' : Type} (j : L -> L') (Inj : forall a b, j a = j b -> a = b) (P : @fact E L -> Prop) : P_life P -> P_life (Re j P).
Proof.
  intros F c d x Pc Pd Wc Wd El Sc Sd La. apply re_says_ in Pc as (c0 & -> & Pc). apply re_says_ in Pd as (d0 & -> & Pd). cbn in El. apply Inj in El. exact (F _ _ _ Pc Pd Wc Wd El Sc Sd La).
Qed.
(** The connection to the client and those to the servers, of whichever
    versions. *)
Theorem life_whole {E Ld Lu Rq : Type} (Dn : @fact E Ld -> Prop) (Up : nat -> @fact E Lu -> Prop) (Asked : Rq -> @spot Ld -> Prop) (Sent : nat -> @spot Lu -> TROrigin.Origin Rq -> Prop) (Given : @spot Ld -> Rq -> option (nat * @spot Lu) -> Prop) :
  P_life Dn -> (forall c, P_life (Up c)) -> P_life (Whole_run Dn Up Asked Sent Given).
Proof. intros A B. apply life_joined. intros [c|]; apply life_re; [now intros a b [= ->]|exact (B c)|now intros a b [= ->]|exact A]. Qed.

(** ** By itself it says something of its own *)
(** One request, and two last responses to it that both sides have at the
    same places and hold for made for it. *)
Definition two_ (n : nat) (who : option nat) : @claim nat bool := Claim who false n (S n) Whole true.
Inductive twice : @fact nat bool -> Prop :=
| T_two n who : n < 2 -> who = None \/ who = Some 0 -> twice (Says (two_ n who))
| T_ask who : who = None \/ who = Some 0 -> twice (Says (Claim who true 0 1 Whole true))
| T_ans n : n < 2 -> twice (Answers (false, n) (true, 0))
| T_end n : n < 2 -> twice (Exits (false, n) false).
Theorem twice_life : Core twice /\ ~ P_life twice.
Proof.
  split.
  - apply less_is. split; [|split; [|split; [|split]]].
    + intros c d Pc Pd [M1 M2]. inversion Pc as [n w L W|w W| |]; inversion Pd as [n' w' L' W'|w' W'| |]; subst; cbn in M1, M2; try discriminate M1.
      * assert (n = n') as <- by lia. unfold Agree, Within. cbn. split; [intros x y; destruct W, W'; subst; congruence|]. repeat split; auto; discriminate.
      * unfold Agree, Within. cbn. split; [intros x y; destruct W, W'; subst; congruence|]. repeat split; auto; discriminate.
    + intros m q c d x y _ Pc Pd _ _ _ _ Wc Wd. assert (Z : forall c x, twice (Says c) -> c_who c = Some x -> x = 0) by (intros c1 x1 H E; inversion H as [n w L W|w W| |]; subst; cbn in E; destruct W; subst; congruence). now rewrite (Z _ _ Pc Wc), (Z _ _ Pd Wd).
    + intros m q r _ R. inversion R.
    + intros m c S. inversion S.
    + intros m b b' H H'. inversion H; inversion H'; subst; reflexivity.
  - intros F. pose proof (F (two_ 0 (Some 0)) (two_ 1 (Some 0)) 0 (T_two 0 _ ltac:(lia) (or_intror eq_refl)) (T_two 1 _ ltac:(lia) (or_intror eq_refl)) eq_refl eq_refl eq_refl) as Q. cbn in Q. unfold Some_unit in Q. cbn in Q. lia.
Qed.
