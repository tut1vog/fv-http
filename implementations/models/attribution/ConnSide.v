(** * DELTA-IV (B2): such a connection in the terms of SD 2.1

    A connection of [ConnRun] is read as a [TRRelay.side]: what SD 2.1 has
    of one connection.  No definition of SD 2.1 is changed.

    - [CDeeds], [CFacts]: two lines, requests ([true]) and responses; a unit
      is a piece or an item.  A request goes on until its [Last]; a response
      with the interim ones before it goes on until its [Fin].  That makes
      no difference between interim and final that is on the wire: it says
      nothing of [Inter] and [Part];
    - [used_for]: the item is used for a request.  It is what the proxy has
      on record ([Got]), and nothing about its place or its source;
    - [made_for], [made_none] (B2-01): the item was made for the request
      that begins at a place on the wire, or for none: that of which the
      source had read nothing, and that which begins where the proxy has put
      no beginning, is none of the proxy's requests;
    - [conn_fair]: it is [Fair], in every run, with a desync or without;
    - [conn_desync] (B2-03): there is a desync exactly where one of the two
      lines has one, of a message, or an item is [astray];
    - [conn_safe_is]: there is none exactly where the cuts of both lines fit
      and each item that was used is [attributed]. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts.
From FvHttp Require Import TRCommon TRDesync TRBreach TRUnits TRSpots TRRelay.
From DMAttr Require Import LineCuts ConnRun.
Import ListNotations.
Set Default Goal Selector "!".

(** ** What is read off the two histories *)
Section Read.
Variables (ph : list pev) (sh : list sev).
Definition put_marks : list bool := lasts (puts ph).
Definition read_marks : list bool := lasts (takes sh).
Definition made_marks : list bool := finals (map i_kind (emits sh)).
Definition used_marks : list bool := finals (gots ph).
Definition wrote (l : bool) : list bool := if l then put_marks else made_marks.
Definition read (l : bool) : list bool := if l then read_marks else used_marks.
Definition gone (l : bool) : Prop := if l then In Leave ph else In Shut sh.
(** The proxy's request that begins there, and its number. *)
Definition asks (a : nat) : Prop := opens put_marks a /\ a < length put_marks.
Definition number (a : nat) : nat := trues (firstn a put_marks).
Inductive CDeeds : deed bool -> Prop :=
| CD_put l a z e : LDeeds (wrote l) (read l) (gone l) (Put tt a z e) -> CDeeds (Put l a z e)
| CD_got l a z v : LDeeds (wrote l) (read l) (gone l) (Got tt a z v) -> CDeeds (Got l a z v)
| CD_ask a : asks a -> CDeeds (Asked (true, a) (number a)).
Inductive CFacts : @fact nat bool -> Prop :=
| CF_say l a z e : LSays (wrote l) (read l) (gone l) a z e -> CFacts (Says (Claim None l a z e true))
| CF_who a : asks a -> CFacts (Says (Claim (Some (number a)) true a (S a) Part true)).
Definition used_for (_ : unit) (p n : nat) : Prop := nth_error (claims ph) p = Some n.
Definition made_for (_ : unit) (p : nat) (q : bool * nat) : Prop := fst q = true /\ nth_error (roots [] sh) p = Some (Some (snd q)) /\ asks (snd q).
Definition made_none (_ : unit) (p : nat) : Prop := nth_error (roots [] sh) p = Some None \/ exists a, nth_error (roots [] sh) p = Some (Some a) /\ ~ asks a.
Definition conn_side : side bool unit := Side _ _ CFacts CDeeds used_for made_for made_none (fun _ _ _ => False) (fun _ _ => False).

(** *** The two ways to go wrong (B2-05) *)
Definition sourceless : Prop := exists p n, used_for tt p n /\ made_none tt p.
Definition misgiven : Prop := exists p n a, used_for tt p n /\ made_for tt p (true, a) /\ number a <> n.
Definition attributed : Prop := forall p n, used_for tt p n -> exists a, made_for tt p (true, a) /\ number a = n.
Definition line_ok (l : bool) : Prop := Fit (wrote l) (read l) (gone l).

Lemma asks_dec a : asks a \/ ~ asks a.
Proof. unfold asks. destruct (opens_dec put_marks a), (Nat.lt_ge_cases a (length put_marks)); [now left|right; lia|right; tauto|right; tauto]. Qed.
Lemma asks_block a : asks a -> LDeeds (wrote true) (read true) (gone true) (Put tt a (S a) Open_).
Proof. intros [O L]. apply LP_out. constructor; [exact O|lia|exact L|intros; lia]. Qed.
Lemma deeds_line l (d : deed unit) : match d with Put _ a z e => CDeeds (Put l a z e) <-> LDeeds (wrote l) (read l) (gone l) (Put tt a z e) | Got _ a z v => CDeeds (Got l a z v) <-> LDeeds (wrote l) (read l) (gone l) (Got tt a z v) | _ => True end.
Proof. destruct d; try exact I; split; intros H; [now inversion H|now constructor|now inversion H|now constructor]. Qed.
Lemma message_line : D_message CDeeds <-> exists l, D_message (LDeeds (wrote l) (read l) (gone l)).
Proof.
  split.
  - intros D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; exists l; apply (deeds_line l (Put tt _ _ _)) in O; apply (deeds_line l (Got tt _ _ _)) in G.
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + exact (DM_long _ _ _ _ _ _ O G M).
    + exact (DM_cut _ _ _ _ _ O G M).
  - intros (l & D). destruct D as [[] a z e a' z' v O G M|[] a z e a' z' v O G M1 M2|[] a z e z' O G M|[] a z z' v O G M|[] a z z' O G M]; apply (deeds_line l (Put tt _ _ _)) in O; apply (deeds_line l (Got tt _ _ _)) in G.
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + exact (DM_long _ _ _ _ _ _ O G M).
    + exact (DM_cut _ _ _ _ _ O G M).
Qed.
Lemma only_message : Desync CDeeds <-> D_message CDeeds.
Proof.
  split; [|now left]. intros [D|[D|[D|D]]]; [exact D|..]; exfalso.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & M & _). inversion M.
  - destruct D as [m q n n' M _ _ _|l a z e p n _ _ M _|m r q q' q0 M _ _ _|m r q q' M _ _|m r q M _]; inversion M.
  - destruct D as (m & x & y & M & _). inversion M.
Qed.
Lemma facts_core : length read_marks <= length put_marks -> length used_marks <= length made_marks -> (Core CFacts <-> ~ Desync CDeeds).
Proof.
  intros Lq Ls. rewrite only_message, message_line.
  assert (Le : forall l, length (read l) <= length (wrote l)) by (intros []; assumption). split.
  - intros C (l & D). revert D; apply (proj1 (line_exact (wrote l) (read l) (gone l) (Le l))). intros a z e a' z' e' H H' M. destruct (k_line _ C _ _ (CF_say _ _ _ _ H) (CF_say _ _ _ _ H') (conj eq_refl M)) as (_ & E & _ & W & W'). split; [exact E|]. split; [exact W|exact W'].
  - intros N. assert (SS : forall l, Says_same (wrote l) (read l) (gone l)) by (intros l; apply line_exact; [apply Le|]; intros D; apply N; now exists l). constructor.
    + assert (X : forall f, CFacts f -> exists c l a z e, f = Says c /\ c_line c = l /\ c_from c = a /\ c_to c = z /\ c_ext c = e /\ c_last c = true /\ LSays (wrote l) (read l) (gone l) a z e /\ (forall n, c_who c = Some n -> n = number a)).
      { intros f H. destruct H as [l a z e H|a H]; [eexists _, l, a, z, e; repeat split; [exact H|discriminate]|eexists _, true, a, (S a), Part; repeat split; [exact (put_says _ _ _ tt _ _ _ (asks_block _ H))|cbn; congruence]]. }
      intros c d A B [Li M]. apply X in A as (c0 & l & a & z & e & [= <-] & El & Ea & Ez & Ee & Lc & Hc & Wc). apply X in B as (d0 & l' & a' & z' & e' & [= <-] & El' & Ea' & Ez' & Ee' & Lc' & Hd & Wd).
      subst l l' a a' z z' e e'. rewrite <- Li in Hd. destruct (SS _ _ _ _ _ _ _ Hc Hd M) as (E & W & W'). split; [|split; [exact E|split; [congruence|split; [exact W|exact W']]]].
      intros x y Hx Hy. rewrite (Wc _ Hx), (Wd _ Hy). now rewrite E.
    + intros m q c d x y H. inversion H.
    + intros m q r H. inversion H.
    + intros m c H. inversion H.
    + intros m b b' H. inversion H.
Qed.
Lemma number_one a b : asks a -> asks b -> number a = number b -> a = b.
Proof.
  assert (G : forall a b, opens put_marks b -> a < b -> b <= length put_marks -> number a < number b).
  { intros x y O L Ly. destruct y as [|m]; [lia|]. cbn in O. unfold number. pose proof (firstn_skipn m put_marks) as Q. assert (E : firstn (S m) put_marks = firstn m put_marks ++ [true]).
    { clear - O. revert m O. induction put_marks as [|c l IH]; intros [|m] O; try discriminate O; [injection O as ->; reflexivity|]. cbn in O. cbn [firstn app]. f_equal. now apply IH. }
    rewrite E, trues_app. assert (F : firstn m put_marks = firstn x put_marks ++ skipn x (firstn m put_marks)) by (rewrite <- (firstn_skipn x (firstn m put_marks)) at 1; now rewrite firstn_firstn, Nat.min_l by lia). rewrite F, trues_app. cbn. lia. }
  intros [O L] [O' L'] E. destruct (Nat.lt_trichotomy a b) as [Q|[Q|Q]]; [|exact Q|]; exfalso; [pose proof (G _ _ O' Q ltac:(lia))|pose proof (G _ _ O Q ltac:(lia))]; lia.
Qed.

Hypothesis W : length read_marks <= length put_marks /\ length used_marks <= length made_marks.
Hypothesis Lu : length (claims ph) <= length (emits sh).
Theorem conn_fair : Fair conn_side.
Proof.
  constructor; cbn [conn_side s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f H. destruct H; exact I.
  - intros d H. destruct H; exact I.
  - apply facts_core; apply W.
  - intros x p [l a] (E & _ & A). cbn in E, A. subst l. exists (number a). split; [now constructor|]. split; [intros n H; now inversion H|]. split.
    + eexists. split; [exact (CF_who _ A)|]. repeat split. unfold Some_unit. cbn. lia.
    + intros c n H E Q. inversion H as [? ? ? ? H0|a0 A0]; subst; [discriminate Q|]. injection E as ->. injection Q as <-. reflexivity.
  - intros l p n n' [].
  - intros _ x p n n' T T'. left. unfold used_for in *. congruence.
  - intros _ x p n T. pose proof (nth_low _ _ _ T) as L. destruct (nth_in (roots [] sh) p) as [[a|] N]; [rewrite roots_len; lia| |right; now left]. destruct (asks_dec a) as [A|A]; [left; now exists (true, a)|right; right; now exists a].
  - intros x p [l a] [l' a'] (E & N & _) (E' & N' & _). cbn in *. congruence.
  - intros x p [l a] (E & N & A) [N'|(a' & N' & A')]; cbn in *; congruence.
  - intros q q' j A A'. revert A'. inversion A as [| |a B]; subst. intros A'. inversion A' as [| |a' B' Q]; subst. f_equal. apply number_one; auto.
  - intros q i j A A'. inversion A; subst. now inversion A'.
  - intros q j c _ H _ _. now inversion H.
Qed.
Lemma conn_tight : ~ Loose_on conn_side. Proof. intros (l & p & n & [] & _). Qed.
Lemma strays_are : Stray_on conn_side <-> sourceless \/ misgiven.
Proof.
  split.
  - intros (x & p & n & T & [N|(q & j & F & A & Ne)]); [left; exists p, n; auto|right]. destruct q as [l a]. pose proof F as (E & _). cbn in E. subst l. exists p, n, a. split; [exact T|]. split; [exact F|]. inversion A; subst. exact Ne.
  - intros [(p & n & T & N)|(p & n & a & T & F & Ne)]; exists tt, p, n; (split; [exact T|]); [now left|right]. exists (true, a), (number a). split; [exact F|]. split; [constructor; apply F|exact Ne].
Qed.
Theorem conn_desync : Desync_on conn_side <-> D_message (LDeeds (wrote true) (read true) (gone true)) \/ D_message (LDeeds (wrote false) (read false) (gone false)) \/ sourceless \/ misgiven.
Proof.
  rewrite (side_desync _ conn_fair). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ conn_fair)). fold (Stray_on conn_side). rewrite strays_are. cbn [conn_side s_deeds]. rewrite only_message, message_line. pose proof conn_tight as T. split.
  - intros [[([|] & D)|D]|D]; tauto.
  - intros [D|[D|D]]; [left; left; now exists true|left; left; now exists false|left; now right].
Qed.
Lemma attributed_is : attributed <-> ~ sourceless /\ ~ misgiven.
Proof.
  split.
  - intros A. split.
    + intros (p & n & T & N). destruct (A _ _ T) as (a & F & _). exact (f_not _ conn_fair tt _ _ F N).
    + intros (p & n & a & T & F & Ne). destruct (A _ _ T) as (a' & F' & E). pose proof (f_for _ conn_fair tt _ _ _ F F') as Q. injection Q as ->. auto.
  - intros [A B] p n T. destruct (f_cause _ conn_fair conn_tight tt p n T) as [([l a] & F)|N]; [|destruct A; now exists p, n]. pose proof F as (E & _). cbn in E. subst l. exists a. split; [exact F|]. destruct (Nat.eq_dec (number a) n) as [Q|Q]; [exact Q|]. destruct B. now exists p, n, a.
Qed.
Theorem conn_safe_is : ~ Desync_on conn_side <-> line_ok true /\ line_ok false /\ attributed.
Proof. rewrite conn_desync, attributed_is. unfold line_ok. rewrite !fit_is by apply W. tauto. Qed.
End Read.

(** ** In a run *)
Section Run.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Lemma sound_marks ph sh : Sound ph sh -> length (read_marks sh) <= length (put_marks ph) /\ length (used_marks ph) <= length (made_marks sh).
Proof. intros [_ _ A B (z & E)]. unfold read_marks, put_marks, used_marks, made_marks, lasts, finals. rewrite !length_map. split; [exact A|]. rewrite E, length_app in B. lia. Qed.
Lemma sound_used ph sh : Sound ph sh -> length (claims ph) <= length (emits sh).
Proof. intros [_ _ _ B (z & E)]. rewrite claims_len. rewrite E, length_app in B. lia. Qed.
Theorem run_fair t : crun P S t -> Fair (conn_side (px t) (sc t)).
Proof. intros R. pose proof (crun_sound _ _ O _ R) as H. apply conn_fair; [now apply sound_marks|now apply sound_used]. Qed.
(** The number that SD 2.1 has for a request is the proxy's own (B2-02). *)
Theorem number_is ph a : row (puts ph) -> asks ph a -> exists p, nth_error (puts ph) a = Some p /\ p_no p = number ph a.
Proof. intros R [_ L]. unfold put_marks, lasts in L. rewrite length_map in L. destruct (nth_in _ _ L) as [p N]. exists p. split; [exact N|]. symmetry. now apply row_number. Qed.
End Run.
