(** * SD-2.1-B (file TRMade2Ex): the executions on HTTP/2

    The connection of the first part is that of [HSH2Two.two], in its wire
    format: two requests, on streams 1 and 3, answered in the opposite
    order, and both ends behave as HF's rules say.  SD 2.0 has the core of
    any such connection ([conform_quiet]), so of all that follow.  The
    server has read both requests before it makes any response.  The octets
    0 to 20 of what it sends are the response on stream 3, 21 to 41 that on
    stream 1.

    - [normal_fine]; [other_seen], [none_seen], [late_seen],
      [parts_seen], [swapped_seen]: as in [TRMade3Ex], of HTTP/3;
      [unused_fine]: made for none and never used;
    - [crossed_core]: one made for request 1 comes on stream 3 and is used
      for request 1.  By the source and the use nothing is wrong; if the
      stream counts as a claim there is a desync, and the same five clauses
      see it.  Neither end goes by the stream ([crossed_both]), and
      request 1 has two final responses, request 3 none;
    - [frozen_loses]: nothing that is said of the frames tells.

    In the second, [cut_c], the response on stream 3 is given up by a reset
    after a part of its content, and that on stream 1 goes on and ends.
    - [cut_fine]: the client had used that part for request 3.  Nothing is
      wrong;
    - [cut_seen]: the part was made for request 1.  That the response came
      to nothing does not undo it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ex HSH2Origin HSH2Pair HSH2One HSH2Two TRCommon TRDesync TRFreeTwo TRFreeRun TRUnits TRUnits2 TRSpots TRMade2 TRTurn2.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What SD 2.0 says of two ends that behave *)
Theorem conform_quiet pol limit c s L : IRun c s -> (forall e, Behaves (pol e) (limit e) e c (L e)) -> (forall who, Consistent who c) /\ In_turn2 c /\ Core (Src2 c) /\ ~ Desync2 c.
Proof.
  intros R B. assert (C : forall who, Consistent who c) by (intros who; exact (consistent _ _ _ R (proj1 (behaves_conforms _ _ _ _ _ (B (other who)))) (proj2 (behaves_conforms _ _ _ _ _ (B who))))).
  pose proof (behaves_turn _ _ _ _ (B Server)) as Tu. split; [exact C|]. split; [exact Tu|]. assert (N : ~ Desync2 c) by (intros D; apply desync_u_is in D as [D|D]; [exact (proj1 (free_core c) (free_same _ C Tu) D)|exact (same_sourced _ C D)]). split; [now apply src2_core|exact N].
Qed.

(** ** Executions, checked *)
Definition heldb (l : list frame) (i p : nat) : bool := existsb (fun m => existsb (fun f => (fst f <=? p) && (p <? snd f)) (m_fr m)) (mess_of false (own i l)).
Definition begunb (j : nat) (c : list iev) : bool := match asked2 c j with [] => false | _ => true end.
(** [js]: the streams there may be. *)
Definition js : list nat := [1; 3].
Definition rok (t : list rev2) (s : ist) (e : rev2) : bool := match e with
  | RMake _ => i_says s Server
  | RSay k e => iok s e && carries2 e && (k <? len (makes t))
  | ROf e => iok s e && negb (carries2 e)
  | RTake p n => i_hears s Client && existsb (fun j => heldb (took2 (conn t) false) j p) js && begunb n (conn t) end.
Fixpoint rgo (t : list rev2) (s : ist) (l : list rev2) : option ist := match l with [] => Some s
  | e :: r => if rok t s e then rgo (t ++ [e]) (match e with RSay _ e | ROf e => inext s e | _ => s end) r else None end.
Lemma heldb_ok l i p : heldb l i p = true -> Held l false i p.
Proof.
  unfold heldb. intros H. apply existsb_exists in H as (m & I & H). apply existsb_exists in H as ([a z] & J & H). cbn in H. apply andb_true_iff in H as [H1 H2]. apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. now exists m, a, z.
Qed.
Lemma begunb_is j c : begunb j c = true <-> Begun2 j c.
Proof. unfold begunb, Begun2. destruct (asked2 c j) as [|m l]; split; try discriminate; [intros (m & [])|intros _; exists m; now left|reflexivity]. Qed.
Lemma rgo_run l : forall t s s', RRun t s -> rgo t s l = Some s' -> RRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s s' R G; cbn [rgo] in G; [injection G as <-; now rewrite app_nil_r|]. destruct (rok t s e) eqn:K; [|discriminate G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. refine (IH _ _ _ _ G). destruct e as [src|k e|e|p n]; cbn [rok] in K; rewrite ?andb_true_iff in K.
  - constructor; [exact R|exact K].
  - destruct K as [[A B] C]. exact (RR_say _ _ _ _ _ R (iok_step _ _ A) B (proj1 (Nat.ltb_lt _ _) C)).
  - destruct K as [A B]. exact (RR_of _ _ _ _ R (iok_step _ _ A) (proj1 (negb_true_iff _) B)).
  - destruct K as [[A B] C]. apply existsb_exists in B as (j & _ & B). exact (RR_take _ _ _ _ R (or_intror A) (ex_intro _ j (heldb_ok _ _ _ B)) (proj1 (begunb_is _ _) C)).
Qed.
Definition goes_r (l : list rev2) : bool := match rgo [] ist0 l with Some _ => true | None => false end.
Lemma goes_run l : goes_r l = true -> exists s, RRun l s.
Proof. unfold goes_r. destruct (rgo [] ist0 l) as [s|] eqn:G; [|discriminate]. intros _. exists s. exact (rgo_run l [] ist0 s RR_here G). Qed.

(** *** Whose an octet is *)
Definition size_ (e : rev2) : nat := match e with RSay _ (ISay Server txt _) | ROf (ISay Server txt _) => len txt | _ => 0 end.
Fixpoint owner (p a : nat) (t : list rev2) : option (nat * nat) := match t with [] => None
  | e :: r => match e with
    | RSay k (ISay Server txt x) => match kind_of x with Some (i, _) => if (a <=? p) && (p <? a + len txt) then Some (k, i) else owner p (a + size_ e) r | None => owner p (a + size_ e) r end
    | _ => owner p (a + size_ e) r end end.
Lemma at2_one t e : at2 (conn (t ++ [e])) = at2 (conn t) + size_ e.
Proof. rewrite conn_app, at2_app. f_equal. destruct e as [src|k e|e|p n]; try reflexivity; (destruct e as [[] txt x|w m|w m|w tx y b|w y|w|w b|w]; try reflexivity); unfold at2; cbn; now rewrite app_nil_r. Qed.
Lemma owner_ok p k i t : forall t0, owner p (at2 (conn t0)) t = Some (k, i) -> Spoken (t0 ++ t) p k i.
Proof.
  induction t as [|e t IH]; intros t0 H; [discriminate H|]. change (e :: t) with ([e] ++ t). rewrite app_assoc.
  assert (K : owner p (at2 (conn t0) + size_ e) t = Some (k, i) -> Spoken ((t0 ++ [e]) ++ t) p k i) by (rewrite <- at2_one; apply IH). cbn [owner] in H.
  destruct e as [src|k' e|e|q n]; try exact (K H). destruct e as [[] txt x|w m|w m|w tx y b|w y|w|w b|w]; try exact (K H). destruct (kind_of x) as [[i' kd]|] eqn:Kx; [|exact (K H)]. destruct (_ && _) eqn:Q; [|exact (K H)].
  injection H as -> ->. apply andb_true_iff in Q as [Q1 Q2]. apply Nat.leb_le in Q1. apply Nat.ltb_lt in Q2. exists t0, txt, x, t, kd. rewrite <- app_assoc. auto.
Qed.
Fixpoint cause (c : list iev) (k : nat) (t : list rev2) : option (option nat * list iev) := match t with [] => None
  | RMake src :: r => match k with 0 => Some (src, c) | S k => cause c k r end
  | e :: r => cause (c ++ wire1 e) k r end.
Lemma cause_ok src c t : forall t0 k, cause (conn t0) k t = Some (src, c) -> exists t1, Made (t0 ++ t) (len (makes t0) + k) src t1 /\ conn t1 = c.
Proof.
  induction t as [|e t IH]; intros t0 k H; [discriminate H|]. pose proof (IH (t0 ++ [e])) as K. rewrite conn_app, makes_app, length_app, <- app_assoc in K. cbn [app] in K. destruct e as [src'|n e|e|p n]; cbn [cause] in H; cbn [conn makes flat_map wire1 makes1 app List.length] in K, H; rewrite ?app_nil_r, ?Nat.add_0_r in K; rewrite ?app_nil_r in H; try exact (K _ H).
  destruct k as [|k]; [|specialize (K _ H); now rewrite <- Nat.add_assoc in K]. injection H as -> <-. exists t0. split; [|reflexivity]. exists t. split; [reflexivity|lia].
Qed.
(** Whether the octet was made for that request, and its stream. *)
Definition rightly (t : list rev2) (p n : nat) : option (bool * nat) := match owner p 0 t with None => None | Some (k, i) =>
  match cause [] k t with None => None | Some (Some j, c) => Some ((j =? n) && begunb n c, i) | Some (None, _) => Some (false, i) end end.
Lemma rightly_ok t p n b i : rightly t p n = Some (b, i) -> exists k, Spoken t p k i /\ (b = true <-> Right t k n).
Proof.
  unfold rightly. destruct (owner p 0 t) as [[k i']|] eqn:O; [|discriminate]. apply (owner_ok p k i' t []) in O. destruct (cause [] k t) as [[src c]|] eqn:C; [|discriminate]. apply (cause_ok src c t [] k) in C as (t1 & K & <-). cbn [app makes flat_map List.length Nat.add] in K. intros H.
  assert (Q : Right t k n <-> src = Some n /\ Begun2 n (conn t1)) by (split; [intros (t2 & K' & B); destruct (made_one _ _ _ _ _ _ K' K) as [<- <-]; auto|intros [-> B]; exists t1; auto]).
  exists k. rewrite Q. destruct src as [j|]; injection H as <- <-; (split; [exact O|]); [|split; [discriminate|intros [X _]; discriminate X]]. rewrite andb_true_iff, Nat.eqb_eq, begunb_is. split; intros [A B]; (split; [congruence|exact B]).
Qed.
Definition fine_ (t : list rev2) : bool := forallb (fun e => match e with RTake p n => match rightly t p n with Some (b, _) => b | None => false end | _ => true end) t.
Lemma fine_ok t : fine_ t = true -> ~ Astray t.
Proof.
  intros F (p & n & k & T & O & N). pose proof (proj1 (forallb_forall _ _) F _ T) as Q. cbn in Q. destruct (rightly t p n) as [[b i]|] eqn:E; [|discriminate Q]. subst b. apply rightly_ok in E as (k' & O' & K). rewrite (octet_one _ _ _ _ O (ex_intro _ i O')) in N. apply N, K. reflexivity.
Qed.
Lemma astray_at t p n i : In (RTake p n) t -> rightly t p n = Some (false, i) -> Astray t.
Proof. intros T E. apply rightly_ok in E as (k & O & K). exists p, n, k. split; [exact T|]. split; [now exists i|]. intros Rk. apply K in Rk. discriminate Rk. Qed.
Fixpoint groundb (c : list iev) (t : list rev2) : bool := match t with [] => true
  | RMake (Some j) :: r => (match had2 c j with [] => false | _ => true end) && groundb c r
  | e :: r => groundb (c ++ wire1 e) r end.
Lemma groundb_ok t : forall t0, groundb (conn t0) t = true -> forall t1 j t2, t = t1 ++ RMake (Some j) :: t2 -> had2 (conn (t0 ++ t1)) j <> [].
Proof.
  induction t as [|e t IH]; intros t0 G t1 j t2 E; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as -> E.
  - cbn [groundb] in G. apply andb_true_iff in G as [G _]. rewrite app_nil_r. destruct (had2 (conn t0) j); discriminate.
  - replace (t0 ++ e1 :: t1) with ((t0 ++ [e1]) ++ t1) by (now rewrite <- app_assoc). refine (IH (t0 ++ [e1]) _ t1 j t2 E). rewrite conn_app. cbn [conn flat_map]. rewrite app_nil_r.
    destruct e1 as [[i|]|k e|e|p n]; cbn [groundb] in G; cbn [wire1] in *; rewrite ?app_nil_r in *; [exact (proj2 (proj1 (andb_true_iff _ _) G))|exact G|exact G|exact G|exact G].
Qed.
Lemma grounded_ok t : groundb [] t = true -> Grounded2 t.
Proof. intros G t0 j t3 E. exact (groundb_ok t [] G t0 j t3 E). Qed.

(** ** Sources and uses, put next to a connection *)
(** [g a]: the response that the frame which begins at octet [a] is of. *)
Fixpoint label (g : nat -> nat) (c : list iev) (l : list iev) : list rev2 := match l with [] => []
  | e :: r => (if carries2 e then RSay (g (at2 c)) e else ROf e) :: label g (c ++ [e]) r end.
Definition put_next (c : list iev) (at_ : nat) (g : nat -> nat) (srcs : list (option nat)) (uses : list rev2) : list rev2 :=
  label g [] (firstn at_ c) ++ map RMake srcs ++ label g (firstn at_ c) (skipn at_ c) ++ uses.
Definition use (a z n : nat) : list rev2 := map (fun p => RTake p n) (seq a (z - a)).
(** Before the server says its first frame. *)
Fixpoint first_say (c : list iev) : nat := match c with [] => 0 | ISay Server _ _ :: _ => 0 | _ :: r => S (first_say r) end.

(** ** Two requests, answered in the opposite order *)
Definition two_c : list iev := map shape (told two).
Lemma two_ends : (exists s, IRun two_c s) /\ (forall who, Consistent who two_c) /\ In_turn2 two_c /\ Core (Src2 two_c) /\ ~ Desync2 two_c.
Proof. destruct two_normal as (s & R & B). split; [exists s; exact R|exact (conform_quiet _ _ _ _ _ R B)]. Qed.
(** Response 0 is on stream 3, response 1 on stream 1. *)
Definition by_lane (a : nat) : nat := if a <? 21 then 0 else 1.
(** The content on stream 3 is of response 1 too. *)
Definition mixed (a : nat) : nat := if a <? 10 then 0 else 1.
Definition two_ := put_next two_c (first_say two_c).
Definition both_used : list rev2 := use 0 21 3 ++ use 21 42 1.
Definition normal := two_ by_lane [Some 3; Some 1] both_used.
Definition other := two_ by_lane [Some 1; Some 1] both_used.
Definition none_ := two_ by_lane [None; Some 1] both_used.
Definition unused := two_ by_lane [None; Some 1] (use 21 42 1).
Definition parts_ := two_ mixed [Some 3; Some 1] both_used.
Definition late := put_next two_c 0 by_lane [Some 3; Some 1] both_used.
Definition swapped := two_ by_lane [Some 3; Some 1] (use 0 21 1 ++ use 21 42 1).
Definition crossed_ := two_ by_lane [Some 1; Some 1] (use 0 21 1 ++ use 21 42 1).
Definition Seen (c : list iev) (t : list rev2) : Prop := (exists s, RRun t s) /\ conn t = c /\ Astray t /\ Desync_plus t /\ ~ Core (Facts2 t) /\ Core (Src2 (conn t)) /\ ~ Desync2 (conn t).
Definition Calm (c : list iev) (t : list rev2) : Prop := (exists s, RRun t s) /\ conn t = c /\ ~ Astray t /\ ~ Desync_plus t /\ Core (Facts2 t) /\ Core (Src2 (conn t)) /\ ~ Desync2 (conn t).
Section On.
Variable c : list iev.
Hypothesis Co : (forall who, Consistent who c) /\ In_turn2 c /\ Core (Src2 c) /\ ~ Desync2 c.
Lemma seen_by t : goes_r t = true -> conn t = c -> Astray t -> Seen c t.
Proof.
  intros G E A. destruct (goes_run _ G) as (s & W). destruct Co as (C & _ & V). rewrite <- E in C, V. split; [eauto|]. split; [exact E|]. split; [exact A|]. split; [now apply (sound_desync _ _ W C)|]. split; [intros X; exact (proj1 (sound_verdict _ _ W C) X A)|exact V].
Qed.
Lemma calm_by t : goes_r t = true -> conn t = c -> ~ Astray t -> Calm c t.
Proof.
  intros G E A. destruct (goes_run _ G) as (s & W). destruct Co as (C & _ & V). rewrite <- E in C, V. split; [eauto|]. split; [exact E|]. split; [exact A|]. split; [intros X; exact (A (proj1 (sound_desync _ _ W C) X))|]. split; [exact (proj2 (sound_verdict _ _ W C) A)|exact V].
Qed.
End On.
Definition two_co := proj2 two_ends.
Theorem normal_fine : Calm two_c normal /\ Grounded2 normal.
Proof. split; [apply (calm_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem other_seen : Seen two_c other /\ Grounded2 other.
Proof. split; [apply (seen_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 3 3); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem none_seen : Seen two_c none_ /\ Grounded2 none_.
Proof. split; [apply (seen_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 3 3); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem unused_fine : Calm two_c unused.
Proof. apply (calm_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]. Qed.
(** The label on the response is that of [normal]. *)
Theorem late_seen : Seen two_c late /\ makes late = makes normal.
Proof. split; [apply (seen_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 3 3); [vm_compute; tauto|vm_compute; reflexivity]]|vm_compute; reflexivity]. Qed.
(** The first octet of the response is right, and one of its content is not. *)
Theorem parts_seen : Seen two_c parts_ /\ Grounded2 parts_ /\ rightly parts_ 0 3 = Some (true, 3) /\ rightly parts_ 10 3 = Some (false, 3).
Proof. split; [apply (seen_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 10 3 3); [vm_compute; tauto|vm_compute; reflexivity]]|]. split; [apply grounded_ok; vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
Theorem swapped_seen : Seen two_c swapped /\ Grounded2 swapped.
Proof. split; [apply (seen_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 1 3); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem frozen_loses : forall P : list iev -> Prop, ~ (forall t s, RRun t s -> Grounded2 t -> (P (conn t) <-> Astray t)).
Proof.
  intros P H. destruct normal_fine as (((s & W) & E & A & _) & G), other_seen as (((s' & W') & E' & A' & _) & G'). apply A. apply (H _ _ W G). rewrite E, <- E'. now apply (H _ _ W' G').
Qed.
Corollary frozen_facts_lose : (forall f, Src2 (conn normal) f <-> Src2 (conn other) f) /\ ~ Astray normal /\ Astray other /\ ~ (forall f, Facts2 normal f <-> Facts2 other f).
Proof.
  destruct normal_fine as (((s & W) & E & A & _) & _), other_seen as (((s' & W') & E' & A' & _) & _). split; [intros f; now rewrite E, E'|]. split; [exact A|]. split; [exact A'|]. intros F. apply A. exact (proj2 (facts_keep _ _ _ _ W W' F) A').
Qed.

(** *** Two errors that meet *)
Theorem crossed_core : Calm two_c crossed_ /\ Grounded2 crossed_ /\ Crossed crossed_ /\ Desync_t crossed_ (Strict_takes crossed_) /\ ~ Core (Facts_ crossed_ (Strict_takes crossed_)).
Proof.
  assert (Ca : Calm two_c crossed_) by (apply (calm_by _ two_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]). split; [exact Ca|]. split; [apply grounded_ok; vm_compute; reflexivity|].
  assert (Cr : Crossed crossed_).
  { assert (Q : rightly crossed_ 0 1 = Some (true, 3)) by (vm_compute; reflexivity). apply rightly_ok in Q as (k & O & K). exists 0, 1, k, 3. split; [vm_compute; tauto|]. split; [exact O|]. split; [now apply K|discriminate]. }
  split; [exact Cr|]. destruct Ca as ((s & W) & _). destruct (strict_exact _ _ W) as [S1 S2]. assert (D : Desync_t crossed_ (Strict_takes crossed_)) by (apply S2; now right). split; [exact D|]. intros X. exact (proj1 S1 X D).
Qed.
(** So neither the client nor the server went by the stream. *)
Theorem crossed_both t s : RRun t s -> Consistent Client (conn t) -> Crossed t -> ~ By_filing t /\ ~ Own_stream t.
Proof. intros R C X. split; intros H; [exact (uncrossed _ _ R C (or_introl H) X)|exact (uncrossed _ _ R C (or_intror H) X)]. Qed.

(** ** A response that is given up next to one that is not *)
Definition cut_acts : list act :=
  pass_ Client magic_len (HFXH2Ex.head_ 1 5 (get_ ++ auth (B "a"))) ++ pass_ Client 0 (HFXH2Ex.head_ 3 5 (get_ ++ auth (B "b"))) ++
  pass_ Server 0 (HFXH2Ex.head_ 3 4 HFXH2Ex.ok_) ++ pass_ Server 0 (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ pass_ Server 0 (HFXH2Ex.data_ 3 0 (B "h")) ++ pass_ Server 0 (HFXH2Ex.reset_ 3 8) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "hi")).
Definition cut_c : list iev := map shape (told cut_acts).
Lemma cut_goes : goes cut_acts = true. Proof. vm_compute. reflexivity. Qed.
Lemma cut_small : forallb smallb (told cut_acts) = true. Proof. vm_compute. reflexivity. Qed.
Lemma cut_normal : exists s, H2Normal (fun _ => lim) (fun _ => top) (map shape (told cut_acts)) s (loc_of (ends_in cut_acts)).
Proof. destruct (from_wire lim top (told cut_acts) (ends_in cut_acts) (told_runs cut_acts cut_goes) (smallb_sized _ cut_small)) as (s & R & _ & B0). exists s. split; [exact R|exact B0]. Qed.
Lemma cut_ends : (exists s, IRun cut_c s) /\ (forall who, Consistent who cut_c) /\ In_turn2 cut_c /\ Core (Src2 cut_c) /\ ~ Desync2 cut_c.
Proof.
  destruct cut_normal as (s & R & B). split; [exists s; exact R|exact (conform_quiet _ _ _ _ _ R B)].
Qed.
Definition cut_co := proj2 cut_ends.
(** The head on 3, that on 1, the part on 3, the reset, the rest on 1. *)
Lemma cut_frames : map (fun f => let '(a, z, i, _) := f in (a, z, i)) (wrote2 cut_c false) = [(0, 10, 3); (10, 20, 1); (20, 30, 3); (30, 43, 3); (43, 54, 1)] /\ map m_ext (sent (wrote2 cut_c) false 3) = [Cut] /\ map m_ext (sent (wrote2 cut_c) false 1) = [Over].
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
Definition cut_uses : list rev2 := use 0 10 3 ++ use 10 20 1 ++ use 20 30 3 ++ use 43 54 1.
Definition cut_own (a : nat) : nat := if (a =? 0) || (a =? 20) then 0 else 1.
Definition cut_mixed (a : nat) : nat := if a =? 0 then 0 else 1.
Definition cut_ g := put_next cut_c (first_say cut_c) g [Some 3; Some 1] cut_uses.
Theorem cut_fine : Calm cut_c (cut_ cut_own) /\ Grounded2 (cut_ cut_own).
Proof. split; [apply (calm_by _ cut_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem cut_seen : Seen cut_c (cut_ cut_mixed) /\ Grounded2 (cut_ cut_mixed).
Proof. split; [apply (seen_by _ cut_co); [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 20 3 3); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
