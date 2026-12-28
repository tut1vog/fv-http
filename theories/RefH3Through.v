(** The closed system with refusals, cancellation and GOAWAY comes to its
    end, and at the end every request has its outcome.

    [wide3_bounded]: the transport has only so many events to bring,
    however often the user and the operator act.  [wide3_done]: a run in
    which it has none left, and in which the connection was not broken, is
    through; every request has its answer, or an outcome that says that it
    has none and why.  [wide3_served]: a request that nobody has taken back
    or declined, and that is below the number in the GOAWAY, has its
    answer: neither the resets of other streams nor the GOAWAY touch it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackState HFQpackAudit RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Origin RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life.
From FvHttp Require RefH2App.
Import ListNotations.

(** ** Counting what the transport brings *)
Definition idleb e := match e with H3Leave | H3Cancel _ => true | _ => false end.
Lemma idleb_ok e : idleb e = true <-> idle3 e.
Proof. unfold idle3. destruct e; cbn; split; try discriminate; auto; try (intros [X|(j & X)]; discriminate); eauto. Qed.
Definition begunb (es : list event3) := existsb (fun e => match e with H3Begin _ => true | _ => false end) es.
Definition resetb (es : list event3) id := existsb (fun e => match e with H3Reset i _ => i =? id | _ => false end) es.
Definition stoppedb (es : list event3) id := existsb (fun e => match e with H3Stopped i _ => i =? id | _ => false end) es.
Lemma resetb_ok es id : resetb es id = true <-> reset_in es id.
Proof.
  unfold resetb, reset_in. rewrite existsb_exists. split; [|intros (code & I); exists (H3Reset id code); split; [exact I|apply Nat.eqb_refl]].
  intros (e & I & E). destruct e as [| |i code| | | |]; try discriminate. apply Nat.eqb_eq in E as ->. now exists code.
Qed.
Lemma stoppedb_ok es id : stoppedb es id = true <-> stopped_in es id.
Proof.
  unfold stoppedb, stopped_in. rewrite existsb_exists. split; [|intros (code & I); exists (H3Stopped id code); split; [exact I|apply Nat.eqb_refl]].
  intros (e & I & E). destruct e as [| | |i code| | |]; try discriminate. apply Nat.eqb_eq in E as ->. now exists code.
Qed.
Definition one (b : bool) := if b then 1 else 0.
Definition many (f : nat -> bool) ids := list_sum (map (fun id => one (f id)) ids).
Lemma one_grows a b : one a <= one (a || b). Proof. destruct a, b; cbn; lia. Qed.
Lemma many_grows (f g : nat -> bool) ids : (forall id, f id = true -> g id = true) -> many f ids <= many g ids.
Proof. intros H. unfold many. induction ids as [|id ids IH]; [apply Nat.le_refl|]. cbn [map list_sum fold_right]. specialize (H id). unfold list_sum in *. destruct (f id); [rewrite H by reflexivity|destruct (g id)]; cbn [one]; lia. Qed.
Lemma many_more (f g : nat -> bool) ids id : (forall id, f id = true -> g id = true) -> In id ids -> f id = false -> g id = true -> many f ids < many g ids.
Proof.
  intros H I F G. induction ids as [|i ids IH]; [destruct I|]. pose proof (many_grows f g ids H) as M. unfold many in *. cbn [map list_sum fold_right]. unfold list_sum in *.
  destruct I as [->|I]; [rewrite F, G; cbn [one]; lia|]. specialize (IH I). specialize (H i). destruct (f i); [rewrite H by reflexivity|destruct (g i)]; cbn [one]; lia.
Qed.
Lemma many_least f ids : many f ids <= length ids.
Proof. unfold many. induction ids as [|id ids IH]; [apply Nat.le_refl|]. cbn [map list_sum fold_right length]. unfold list_sum in *. destruct (f id); cbn [one]; lia. Qed.
Definition tally ids js es := load ids es + one (begunb es) + one (over es) + many (resetb es) js + many (stoppedb es) js.
Definition moves (es : list event3) := length (filter (fun e => negb (idleb e)) es).
Lemma tally_grows ids js es e : tally ids js es <= tally ids js (es ++ [e]).
Proof.
  unfold tally. pose proof (load_grows ids es e). unfold begunb, over. rewrite !existsb_app. pose proof (one_grows (existsb (fun e => match e with H3Begin _ => true | _ => false end) es) (existsb (fun e => match e with H3Begin _ => true | _ => false end) [e])).
  pose proof (one_grows (existsb (fun e => match e with H3Ends => true | _ => false end) es) (existsb (fun e => match e with H3Ends => true | _ => false end) [e])).
  assert (R : many (resetb es) js <= many (resetb (es ++ [e])) js) by (apply many_grows; intros id X; unfold resetb in *; now rewrite existsb_app, X).
  assert (S : many (stoppedb es) js <= many (stoppedb (es ++ [e])) js) by (apply many_grows; intros id X; unfold stoppedb in *; now rewrite existsb_app, X). lia.
Qed.
Lemma short_vint n : length (vint n) <= 4.
Proof. unfold vint. repeat (destruct (_ <? _); [cbn [length]; lia|]). cbn [length]. lia. Qed.
Lemma short_notice cut : length (notice3 cut) <= 16.
Proof.
  destruct cut as [n|]; [|cbn; lia]. cbn [notice3]. unfold put_frame. rewrite !length_app. pose proof (short_vint 7). pose proof (short_vint (length (vint62 n))).
  assert (length (vint62 n) <= 8) by (unfold vint62; destruct (_ <? _); [pose proof (short_vint n); lia|cbn [length]; rewrite big_end_length; lia]). lia.
Qed.
Lemma sum_incl (f : nat -> nat) : forall l m, NoDup l -> incl l m -> list_sum (map f l) <= list_sum (map f m).
Proof.
  induction l as [|x l IH]; intros m N I; [cbn; lia|]. inversion N as [|? ? N1 N2]; subst. destruct (in_split x m) as (a & b & ->); [apply I; now left|].
  assert (I' : incl l (a ++ b)) by (intros y Y; pose proof (I y (or_intror Y)) as Z; apply in_app_or in Z as [Z|[Z|Z]]; apply in_or_app; auto; subst; contradiction).
  specialize (IH _ N2 I'). rewrite !map_app, !list_sum_app in *. cbn [map list_sum fold_right]. unfold list_sum in *. cbn [fold_right] in *. lia.
Qed.
Lemma cancels_length ids : length (cancels ids) = list_sum (map (fun i => length (write_feedback (Cancel i))) ids).
Proof. unfold cancels. induction ids as [|i ids IH]; [reflexivity|]. cbn [flat_map map list_sum fold_right]. rewrite length_app, IH. reflexivity. Qed.

Section Through.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3).
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Let J := jobs_good _ _ _ Oc.
Let Pc : player c0 (down here there jobs) (up there jobs) := client_player here there jobs J c0 Oc.
Let Ps : player s0 (up there jobs) (down here there jobs) := server_player here there jobs J.
Let Cs : c_server c0 = false := client_side _ _ _ Oc.
Local Abbreviation up_ := (up there jobs).
Local Abbreviation down_ := (down here there jobs).

(** ** It ends *)
(** What the transport brings next, and what the user or the operator does. *)
Inductive moved3 (cuts : bool) : history * conn3 * conn3 -> history * conn3 * conn3 -> Prop :=
| V_client t c s e : carries cuts (of3 true t) (of3 false t) e -> moved3 cuts (t,c,s) (t ++ [(false,(e,snd (conn3_did c e)))],fst (conn3_did c e),s)
| V_server t c s e : carries cuts (of3 false t) (of3 true t) e -> moved3 cuts (t,c,s) (t ++ [(true,(e,snd (conn3_did s e)))],c,fst (conn3_did s e)).
Inductive wished3 : history * conn3 * conn3 -> history * conn3 * conn3 -> Prop :=
| P_client t c s e : idle3 e -> wished3 (t,c,s) (t ++ [(false,(e,snd (conn3_did c e)))],fst (conn3_did c e),s)
| P_server t c s e : idle3 e -> wished3 (t,c,s) (t ++ [(true,(e,snd (conn3_did s e)))],c,fst (conn3_did s e)).
Lemma moved3_wide cuts t c s t' c' s' : wide3 cuts c0 s0 t c s -> moved3 cuts (t,c,s) (t',c',s') -> wide3 cuts c0 s0 t' c' s'.
Proof. intros C O. inversion O; subst; constructor; auto. Qed.
Lemma wished3_wide cuts t c s t' c' s' : wide3 cuts c0 s0 t c s -> wished3 (t,c,s) (t',c',s') -> wide3 cuts c0 s0 t' c' s'.
Proof. intros C O. inversion O; subst; constructor; auto. Qed.
Definition all_moves (t : history) := moves (events3 (of3 false t)) + moves (events3 (of3 true t)).
Lemma moves_snoc es e : moves (es ++ [e]) = moves es + one (negb (idleb e)).
Proof. unfold moves. rewrite filter_app, length_app. cbn [filter]. destruct (idleb e); cbn; lia. Qed.
Lemma carried_moves cuts p q e : carries cuts p q e -> idleb e = false.
Proof. intros [| | | |]; reflexivity. Qed.
Lemma moved3_more cuts t c s t' c' s' : moved3 cuts (t,c,s) (t',c',s') -> all_moves t' = S (all_moves t).
Proof. intros O. unfold all_moves. inversion O as [? ? ? e B|? ? ? e B]; subst; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite app_nil_r, events3_snoc, moves_snoc, (carried_moves _ _ _ _ B); cbn [negb one]; lia. Qed.
Lemma wished3_same t c s t' c' s' : wished3 (t,c,s) (t',c',s') -> all_moves t' = all_moves t.
Proof. intros O. unfold all_moves. inversion O as [? ? ? e B|? ? ? e B]; subst; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite app_nil_r, events3_snoc, moves_snoc, (proj2 (idleb_ok e) B); cbn [negb one]; lia. Qed.
Local Abbreviation streams_ := (map stream_of (seq 0 (length jobs))).
Lemma script_stream (f : job3 -> list part) id : script (map f jobs) id <> None -> In id streams_.
Proof.
  intros P. unfold script in P. destruct (request_id id) eqn:R; [|now destruct P]. destruct (nth_error (map f jobs) (id / 4)) as [ps|] eqn:N; [|now destruct P].
  assert (S : script (map f jobs) id = Some ps) by (unfold script; now rewrite R). apply script_map in S as (k & j & -> & _ & Nj & _). apply in_map, in_seq. split; [lia|]. apply nth_error_Some. congruence.
Qed.
Lemma more_moves cuts server (f g : job3 -> list part) p q e a : utters server (map f jobs) (acts3 p) -> utters (negb server) (map g jobs) (acts3 q) -> idle3 e \/ carries cuts p q e ->
  moves (events3 q) <= tally (all_ids jobs server) streams_ (events3 q) -> moves (events3 (q ++ [(e,a)])) <= tally (all_ids jobs server) streams_ (events3 (q ++ [(e,a)])).
Proof.
  intros Up Uq B C. rewrite events3_snoc, moves_snoc. pose proof (tally_grows (all_ids jobs server) streams_ (events3 q) e) as G.
  destruct B as [B|B]; [rewrite (proj2 (idleb_ok _) B); cbn [negb one]; lia|]. rewrite (carried_moves _ _ _ _ B). cbn [negb one].
  enough (tally (all_ids jobs server) streams_ (events3 q) < tally (all_ids jobs server) streams_ (events3 q ++ [e])) by lia. clear C.
  unfold tally in *. pose proof (load_grows (all_ids jobs server) (events3 q) e) as G1. unfold begunb, over in *. rewrite !existsb_app in *.
  set (b1 := existsb (fun e => match e with H3Begin _ => true | _ => false end) (events3 q)) in *. set (b2 := existsb (fun e => match e with H3Ends => true | _ => false end) (events3 q)) in *.
  assert (R1 : forall id, resetb (events3 q) id = true -> resetb (events3 q ++ [e]) id = true) by (intros id X; unfold resetb in *; now rewrite existsb_app, X).
  assert (S1 : forall id, stoppedb (events3 q) id = true -> stoppedb (events3 q ++ [e]) id = true) by (intros id X; unfold stoppedb in *; now rewrite existsb_app, X).
  pose proof (many_grows _ _ streams_ R1) as R2. pose proof (many_grows _ _ streams_ S1) as S2.
  destruct B as [Id|d z Bg Nf Nr E Some Fin|id code Bg Nf Nr X|id code Bg N X|N _]; cbn [existsb] in *; rewrite ?orb_false_r in *.
  - assert (b1 = false) as ->. { unfold b1. apply Bool.not_true_iff_false. intros X. apply existsb_exists in X as (e & I & X). rewrite Forall_forall in Id. destruct (Id _ I) as [->|(j & ->)]; discriminate. }
    cbn [orb one]. lia.
  - assert (I : In (r3_sid d) (all_ids jobs server)).
    { assert (In' : forall id, In id streams_ -> In id (all_ids jobs server)) by (intros id I; right; now right).
      destruct (r3_fin d) eqn:F.
      - destruct (Fin eq_refl) as [_ (x & I)]. destruct (ut_ends _ _ _ Up _ _ I) as (ps & P & _). apply In', (script_stream f). congruence.
      - destruct Some as [D|]; [|discriminate]. destruct (ut_streams _ _ _ Up (r3_sid d)) as [X|[(ps & P & _)|[[-> _]|[-> _]]]]; [|apply In', (script_stream f); congruence|left; now rewrite negb_involutive|right; left; now rewrite negb_involutive].
        exfalso. rewrite X in E. apply app_eq_nil in E as [_ E]. apply app_eq_nil in E as [E _]. contradiction. }
    pose proof (load_came _ _ _ I Nf Some) as L. lia.
  - assert (I : In id streams_) by (destruct X as [X|X]; [apply (script_stream f); exact (ut_named _ _ _ Up _ _ (or_introl X))|apply (script_stream g); exact (ut_named _ _ _ Uq _ _ (or_intror X))]).
    pose proof (many_more _ _ streams_ id R1 I ltac:(apply Bool.not_true_iff_false; now rewrite resetb_ok) ltac:(apply resetb_ok; exists code; apply in_or_app; right; now left)). lia.
  - assert (I : In id streams_) by (apply (script_stream f); exact (ut_named _ _ _ Up _ _ (or_intror X))).
    pose proof (many_more _ _ streams_ id S1 I ltac:(apply Bool.not_true_iff_false; now rewrite stoppedb_ok) ltac:(apply stoppedb_ok; exists code; apply in_or_app; right; now left)). lia.
  - assert (b2 = false) as -> by (apply Bool.not_true_iff_false; intros X; apply N; now apply over_ok). cbn [orb one]. lia.
Qed.
(** No more can come than is written, and how much that is is known. *)
Definition wide_room (outs : list (list part)) server := list_sum (map (fun id => S (length (match script outs id with Some ps => written ps | None => [] end) + length my_hello + 16 + length (vint 3) + length (cancels streams_))) (all_ids jobs server)).
Lemma wide_load server (f : job3 -> list part) p q : utters server (map f jobs) (acts3 p) -> flows p q -> load (all_ids jobs server) (events3 q) <= wide_room (map f jobs) server.
Proof.
  intros Up F. unfold load, wide_room. induction (all_ids jobs server) as [|id ids IH]; [cbn; lia|]. cbn [map list_sum fold_right]. unfold list_sum in IH.
  enough (weight3 (events3 q) id <= S (length (match script (map f jobs) id with Some ps => written ps | None => [] end) + length my_hello + 16 + length (vint 3) + length (cancels streams_))) by lia.
  destruct (F id) as [(z & Z) _]. assert (L : length (heard (events3 q) id) <= length (sent (acts3 p) id)) by (rewrite <- Z, length_app; lia). unfold weight3.
  assert (B : (if finnedb (events3 q) id then 1 else 0) <= 1) by (destruct (finnedb _ _); lia).
  destruct (Nat.eq_dec id (my_decoder server)) as [->|Nd].
  { destruct (ut_told _ _ _ Up) as [X|(js & N & I & X)]; rewrite X in L; [cbn [length] in L; lia|]. rewrite length_app in L.
    assert (length (cancels js) <= length (cancels streams_)) by (rewrite !cancels_length; apply sum_incl; [exact N|intros i Ii; apply (script_stream f); auto]). lia. }
  destruct (ut_streams _ _ _ Up id) as [X|[(ps & P & X)|[(_ & cut & _ & X)|(E & _)]]]; [rewrite X in L; cbn [length] in L; lia|rewrite X in L; rewrite P; lia|rewrite X, length_app in L; pose proof (short_notice cut); lia|rewrite negb_involutive in E; contradiction].
Qed.
(** The transport brings only so much, whatever the user and the operator do. *)
Definition wide_limit := wide_room down_ true + wide_room up_ false + 4 * length jobs + 4.
Theorem wide3_bounded cuts t c s : wide3 cuts c0 s0 t c s -> all_moves t <= wide_limit.
Proof.
  intros C. assert (X : moves (events3 (of3 false t)) <= tally (all_ids jobs true) streams_ (events3 (of3 false t)) /\ moves (events3 (of3 true t)) <= tally (all_ids jobs false) streams_ (events3 (of3 true t))).
  { induction C as [|t c s e C [A B] Br|t c s e C [A B] Br]; [split; cbn [of3 flat_map events3 map moves filter length]; lia|..]; destruct (wide3_joined here _ _ _ Oc _ _ _ _ C) as [_ A1 A2 _ _ _ _];
      pose proof (client_utters here _ _ _ Oc _ _ A1) as Uc; pose proof (server_utters here _ _ _ Oc _ _ A2) as Us; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite app_nil_r; split; auto; [exact (more_moves _ true _ _ _ _ _ _ Us Uc Br A)|exact (more_moves _ false _ _ _ _ _ _ Uc Us Br B)]. }
  destruct (wide3_joined here _ _ _ Oc _ _ _ _ C) as [_ A1 A2 F1 F2 _ _]. pose proof (wide_load _ _ _ _ (client_utters here _ _ _ Oc _ _ A1) F1) as L1. pose proof (wide_load _ _ _ _ (server_utters here _ _ _ Oc _ _ A2) F2) as L2.
  unfold all_moves, wide_limit, tally in *. assert (N : length streams_ = length jobs) by now rewrite length_map, length_seq.
  pose proof (many_least (resetb (events3 (of3 false t))) streams_). pose proof (many_least (resetb (events3 (of3 true t))) streams_). pose proof (many_least (stoppedb (events3 (of3 false t))) streams_). pose proof (many_least (stoppedb (events3 (of3 true t))) streams_).
  assert (O : forall b, one b <= 1) by (intros []; cbn; lia). pose proof (O (begunb (events3 (of3 false t)))). pose proof (O (begunb (events3 (of3 true t)))). pose proof (O (over (events3 (of3 false t)))). pose proof (O (over (events3 (of3 true t)))).
  unfold up, down in *. lia.
Qed.
Theorem wide3_ends cuts t c s : wide3 cuts c0 s0 t c s -> Acc (fun y x => moved3 cuts x y) (t,c,s).
Proof.
  intros C. remember (S wide_limit - all_moves t) as n eqn:E. revert t c s C E. induction n as [n IH] using lt_wf_ind. intros t c s C ->. constructor. intros [[t' c'] s'] O.
  pose proof (moved3_wide _ _ _ _ _ _ _ C O) as C'. pose proof (wide3_bounded _ _ _ _ C') as B. pose proof (moved3_more _ _ _ _ _ _ _ O) as L. eapply IH; [|exact C'|reflexivity]. lia.
Qed.

(** ** It ends well *)
Lemma offered_open server msgs es : offered server msgs es -> ~ In H3Ends es.
Proof. induction 1 as [|es e _ IH I|es _ IH _|es d _ IH _ _|es j code _ IH _ _|es j code _ IH _ _]; [intros []|..]; intros X; apply in_app_or in X as [X|[X|[]]]; auto; try discriminate. destruct I as [->|(j & ->)]; discriminate. Qed.
Lemma within_open x0 ins t x : within x0 ins t x -> open_for t.
Proof. intros W. split; [exact (wi_begun _ _ _ _ W)|exact (offered_open _ _ _ (wi_family _ _ _ _ W))]. Qed.
Lemma idle_open es : Forall idle3 es -> ~ In H3Ends es.
Proof. intros F I. rewrite Forall_forall in F. destruct (F _ I) as [X|(j & X)]; discriminate. Qed.
Lemma stays_ways x0 ins t x : stays x0 ins t x -> (Forall idle3 (events3 t) /\ x = x0 /\ acts3 t = []) \/ (within x0 ins t x /\ c_life x = Running3 /\ Forall stream_act (acts3 t)) \/
  (c_server x0 = false /\ c_life x = Finished3 /\ closes (acts3 t) /\ In (H3Give (outcomes x)) (acts3 t) /\ exists t1 t2, t = t1 ++ t2 /\ within x0 ins t1 x) \/
  (c_life x = Finished3 /\ In H3Ends (events3 t)).
Proof.
  intros [t' Id E|t' x' W L F|t1 t2 x' W Sv (F & a0 & Q & _) Q2|t1 t2 x' _ _ _]; [left; auto|right; left; auto|right; right; left|right; right; right].
  - split; [exact Sv|]. split; [exact F|]. rewrite acts3_app, Q2, app_nil_r, Q. split; [exists finished_code; apply in_or_app; right; right; now left|]. split; [apply in_or_app; right; now left|eauto].
  - split; [reflexivity|]. rewrite events3_app. apply in_or_app. right. now left.
Qed.
Lemma stays_over x0 ins t x : opened3 x0 -> stays x0 ins t x -> In H3Ends (events3 t) -> c_life x = Finished3.
Proof.
  intros Op St I. destruct (stays_ways _ _ _ _ St) as [(Id & _)|[(W & _)|[(_ & F & _)|(F & _)]]]; auto; [destruct (idle_open _ Id I)|destruct (proj2 (within_open _ _ _ _ W) I)].
Qed.
Lemma ending_known t c s : wide3 false c0 s0 t c s -> forall who, In H3Ends (events3 (of3 who t)) -> closes (acts3 (of3 false t)).
Proof.
  assert (Idle : forall e, e = H3Ends -> ~ idle3 e) by (intros e -> [X|(j & X)]; discriminate).
  induction 1 as [|t c s e C IH B|t c s e C IH B]; intros who; [destruct who; intros []|..]; rewrite !of3_snoc; destruct who; cbn [Bool.eqb]; rewrite ?app_nil_r, ?events3_snoc, ?acts3_snoc, ?closes_app; intros I.
  - left. exact (IH true I).
  - left. apply in_app_or in I as [I|[E|[]]]; [exact (IH false I)|]. destruct B as [B|B]; [destruct (Idle _ E B)|]. subst e. inversion B as [| | | |_ X]; subst. destruct X as [X|[X|X]]; [discriminate|destruct (proj2 (w3_closes _ _ _ _ _ _ _ _ (wide3_holds here _ _ _ Oc _ _ _ _ C)) X)|exact X].
  - apply in_app_or in I as [I|[E|[]]]; [exact (IH true I)|]. destruct B as [B|B]; [destruct (Idle _ E B)|]. subst e. inversion B as [| | | |_ X]; subst. destruct X as [X|[X|X]]; [discriminate|exact X|destruct (proj2 (w3_closes _ _ _ _ _ _ _ _ (wide3_holds here _ _ _ Oc _ _ _ _ C)) X)].
  - exact (IH false I).
Qed.
Lemma running_client t x : within c0 down_ t x -> c_life x = Finished3 -> forall k j, nth_error jobs k = Some j -> got x (stream_of k) = true.
Proof.
  intros U F k j N. destruct (client_within here _ _ _ Oc _ _ U) as (A & B & C). pose proof (wi_sound _ _ _ _ U) as So. destruct (c_lanes there jobs _ _ _ So A B C _ _ N) as (l & _ & L & _).
  pose proof (so_life _ _ _ So) as Lf. unfold lifeful in Lf. rewrite A, F in Lf. destruct (all_got x) eqn:G; [|discriminate]. unfold all_got in G. rewrite forallb_forall in G. apply G. unfold lane_ids. destruct (lane_in _ _ _ L) as [I <-]. now apply in_map.
Qed.
(** When the client has finished, every request has an outcome that says
    what became of it, and the user has been given them all. *)
Definition settled3 t c s := forall k j, nth_error jobs k = Some j -> exists x, nth_error (outcomes c) k = Some (stream_of k,x) /\ x <> Lost3 /\ fate here there t c s (stream_of k) j x.
Theorem client3_settled t c s : wide3 false c0 s0 t c s -> c_life c = Finished3 -> settled3 t c s /\ In (H3Give (outcomes c)) (acts3 (of3 false t)) /\ closes (acts3 (of3 false t)).
Proof.
  intros C F. pose proof (ending_known _ _ _ C false) as K. pose proof (wide3_holds here _ _ _ Oc _ _ _ _ C) as W. destruct (wide3_joined here _ _ _ Oc _ _ _ _ C) as [_ A _ _ _ _ _].
  assert (X : In (H3Give (outcomes c)) (acts3 (of3 false t)) /\ closes (acts3 (of3 false t)) /\ exists t1 t2, of3 false t = t1 ++ t2 /\ within c0 down_ t1 c).
  { revert K F. generalize (of3 false t) A. clear - Pc. intros u A K F. inversion A as [t' Id E E1 E2|t' x' U L' Fs E1 E2|t1 t2 x' U Sv (L & a0 & Q & Fs) E E1 E2|t1 t2 x' St Lx E E1 E2]; subst.
    - rewrite (proj1 (opened_fresh _ (pl_opened _ _ _ Pc))) in F. discriminate.
    - congruence.
    - rewrite acts3_app, E, app_nil_r, Q. split; [apply in_or_app; right; now left|]. split; [exists finished_code; apply in_or_app; right; right; now left|]. eauto.
    - exfalso. assert (X : closes (acts3 (t1 ++ (H3Ends,lost x') :: t2))) by (apply K; rewrite events3_app; apply in_or_app; right; now left).
      rewrite acts3_app in X. change (acts3 ((H3Ends,lost x') :: t2)) with (lost x' ++ acts3 t2) in X. rewrite E, app_nil_r, closes_app in X. destruct X as [X|X]; [|exact (lost_open _ X)].
      destruct (stays_ways _ _ _ _ St) as [(_ & _ & Y)|[(_ & _ & Y)|[(_ & Y & _)|(Y & _)]]]; [rewrite Y in X; destruct X as (k & [])|exact (proj1 (no_close _ Y) X)|destruct Lx; congruence|destruct Lx; congruence]. }
  destruct X as (X1 & X2 & t1 & t2 & _ & U). split; [|auto]. intros k j N. destruct (w3_results _ _ _ _ _ _ _ _ W) as [_ R]. destruct (R _ _ N) as (x & O & Fa). exists x. split; [exact O|]. split; [|exact Fa]. intros ->.
  pose proof (running_client _ _ U F _ _ N) as G. destruct (client_within here _ _ _ Oc _ _ U) as (A1 & A2 & A3). rewrite (outcomes_at _ _ _ _ A3 N) in O. injection O as O. unfold got in G. apply existsb_exists in G as ((a & y) & G & E). cbn [fst] in E. apply Nat.eqb_eq in E. subst a.
  pose proof (find_got (stream_of k) (c_got c)) as Z. destruct (find _ _) as [z|]; [|exact (Z _ G)]. rewrite O in Z. destruct (as_got _ _ _ (a_asking _ _ _ (wi_sound _ _ _ _ U) A1) _ _ Z) as (l & _ & []).
Qed.

(** *** A run with nothing left to come *)
(** A stream that is over for the server is one that it has ended. *)
Lemma through_server t x id : within s0 up_ t x -> through x id -> ended_by (acts3 t) id \/ exists code, In (H3Drop id code) (acts3 t).
Proof.
  intros U (l & L & S). destruct (server_within here _ _ _ _ U) as [Sv Nm]. pose proof (wi_sound _ _ _ _ U) as So. pose proof (t_serving _ _ _ So Sv) as Sd.
  assert (O : over3 x id = true).
  { destruct (l_quit l) eqn:Q; [exact (proj2 (se_lanes _ Sd _ _ L) Q)|]. unfold spent in S. rewrite Q, orb_false_r in S. destruct (t_whole there jobs J _ _ _ So Sv (wi_family _ _ _ _ U) (wi_tidy _ _ _ _ U) _ _ L S Q) as (_ & _ & _ & _ & W & _).
    pose proof (content_done _ _ _ _ (so_core _ _ _ So) (so_content _ _ _ So) _ _ L) as Y. rewrite Sv in Y. apply over_in. destruct (Y (or_introl W)); auto. }
  rewrite <- (co_shut _ _ _ (proj1 (so_core _ _ _ So))) in O. unfold shut in O. apply existsb_exists in O as (a & I & E). destruct a as [i b [|]|i code|i code|rs|code]; cbn [shut1] in E; try discriminate; apply Nat.eqb_eq in E; subst i; [left; now exists b|right; now exists code].
Qed.
(** A stream that is over for the client has given its outcome. *)
Lemma through_client t x id : within c0 down_ t x -> through x id -> got x id = true.
Proof.
  intros U (l & L & S). destruct (client_within here _ _ _ Oc _ _ U) as (Sv & Nm & Jb). pose proof (wi_sound _ _ _ _ U) as So. pose proof (a_asking _ _ _ So Sv) as Sd.
  destruct (l_quit l) eqn:Q; [exact (as_quit _ _ _ Sd _ _ L Q)|]. unfold spent in S. rewrite Q, orb_false_r in S. destruct (as_only _ _ _ Sd _ _ (or_introl L)) as (k & _ & A & ->). rewrite Jb in A. apply nth_error_Some in A. destruct (nth_error jobs k) as [j|] eqn:N; [|contradiction].
  destruct (c_lanes there jobs _ _ _ So Sv Nm Jb _ _ N) as (l' & _ & L' & D & _). assert (l' = l) as -> by congruence.
  destruct (offered_whole _ _ _ _ _ _ _ So (client_offered here _ _ _ Oc _ _ U) (wi_tidy _ _ _ _ U) (down_parts here there jobs J) L S Q) as (ps & P & _ & X). apply script_map in P as (k' & j' & Ek & _ & N' & ->). apply jobs_apart in Ek as <-. assert (j' = j) as -> by congruence.
  rewrite D in X. destruct (X _ (sn_scan _ _ _ (answered_so here _ _ (job_fine _ _ J _ _ N)))) as (W & _). pose proof (content_done _ _ _ _ (so_core _ _ _ So) (so_content _ _ _ So) _ _ L) as Y. rewrite Sv in Y. exact (Y (or_introl W)).
Qed.
(** What one side has ended, the other can still be told of. *)
Lemma told_soon cuts p q id : flows p q -> open_for q -> ended_by (acts3 p) id \/ (exists code, In (H3Drop id code) (acts3 p)) -> (exists e, carries cuts p q e) \/ finned (events3 q) id \/ reset_in (events3 q) id.
Proof.
  intros F Op En. destruct (finnedb (events3 q) id) eqn:Fb; [right; left; now apply finnedb_ok|]. destruct (resetb (events3 q) id) eqn:Rb; [right; right; now apply resetb_ok|]. left.
  assert (Nf : ~ finned (events3 q) id) by (rewrite <- finnedb_ok; congruence). assert (Nr : ~ reset_in (events3 q) id) by (rewrite <- resetb_ok; congruence). destruct En as [En|(code & I)].
  - destruct (F id) as [(z & Z) _]. exists (H3Came (mkDelivery id z true)). apply C_came with (z := []); cbn [r3_sid r3_data r3_fin]; auto. now rewrite app_nil_r.
  - exists (H3Reset id code). apply C_reset; auto.
Qed.
Definition finished_well t c s := c_life c = Finished3 /\ c_life s = Finished3 /\ In (H3Give (outcomes c)) (acts3 (of3 false t)) /\ closes (acts3 (of3 false t)) /\ settled3 t c s.
Theorem wide3_done t c s : wide3 false c0 s0 t c s -> (exists y, moved3 false (t,c,s) y) \/ finished_well t c s.
Proof.
  intros C. pose proof (ending_known _ _ _ C) as K. destruct (wide3_joined here _ _ _ Oc _ _ _ _ C) as [_ A1 A2 F1 F2 _ _].
  assert (Go : (exists e, carries false (of3 true t) (of3 false t) e) \/ (exists e, carries false (of3 false t) (of3 true t) e) -> exists y, moved3 false (t,c,s) y) by (intros [(e & B)|(e & B)]; eexists; econstructor; exact B).
  assert (Cl : c_life c = Finished3 -> (exists y, moved3 false (t,c,s) y) \/ finished_well t c s).
  { intros F. destruct (client3_settled _ _ _ C F) as (S & G & Y). destruct (over (events3 (of3 true t))) eqn:O.
    - right. split; [exact F|]. split; [|auto]. apply over_ok in O. exact (stays_over _ _ _ _ (pl_opened _ _ _ Ps) A2 O).
    - left. apply Go. right. exists H3Ends. apply C_ends; [intros I; apply over_ok in I; congruence|auto]. }
  destruct (stays_ways _ _ _ _ A1) as [(Id & _)|[(Uc & Lc & Fc)|[(_ & F & _)|(F & _)]]]; [left; apply Go; left; exists (H3Begin alpn_h3); now apply C_begin| |exact (Cl F)|exact (Cl F)].
  assert (Nf : forall who, ~ In H3Ends (events3 (of3 who t))) by (intros who I; exact (proj1 (no_close _ Fc) (K who I))).
  destruct (stays_ways _ _ _ _ A2) as [(Id & _)|[(Us & Ls & Fs)|[(X & _)|(_ & X)]]]; [left; apply Go; right; exists (H3Begin alpn_h3); now apply C_begin| |discriminate X|destruct (Nf true X)].
  left. apply Go. destruct (client_within here _ _ _ Oc _ _ Uc) as (Sv & Nm & Jb). pose proof (wi_sound _ _ _ _ Uc) as So. pose proof (so_life _ _ _ So) as Lf. unfold lifeful in Lf. rewrite Sv, Lc in Lf. destruct (all_got c) eqn:G; [discriminate|]. clear Lf.
  assert (X : exists id l, lane_of (m_lanes (c_in c)) id = Some l /\ got c id = false).
  { unfold all_got in G. apply Bool.not_true_iff_false in G. destruct (existsb (fun id => negb (got c id)) (lane_ids (c_in c))) eqn:Y.
    - apply existsb_exists in Y as (id & I & Y). apply negb_true_iff in Y. exists id. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [eauto|]. apply lane_out in L. contradiction.
    - destruct G. apply forallb_forall. intros id I. destruct (got c id) eqn:Z; [reflexivity|]. assert (existsb (fun id => negb (got c id)) (lane_ids (c_in c)) = true) by (apply existsb_exists; exists id; split; [exact I|now rewrite Z]). congruence. }
  destruct X as (id & l & L & Ng). destruct (as_only _ _ _ (a_asking _ _ _ So Sv) _ _ (or_introl L)) as (k & _ & A & ->). rewrite Jb in A. apply nth_error_Some in A. destruct (nth_error jobs k) as [j|] eqn:N; [|contradiction].
  destruct (client_asking here _ _ _ Oc _ _ _ _ Uc N) as (Nu & _ & En).
  destruct (told_soon false _ _ _ F1 (within_open _ _ _ _ Us) (or_introl En)) as [B|B]; [now right|]. pose proof (through_server _ _ _ Us (wi_through _ _ _ _ Us _ Nu B)) as En2.
  destruct (told_soon false _ _ _ F2 (within_open _ _ _ _ Uc) En2) as [B'|B']; [now left|]. rewrite (through_client _ _ _ Uc (wi_through _ _ _ _ Uc _ Nu B')) in Ng. discriminate.
Qed.
(** From every state of such a run the transport alone leads to the end. *)
Theorem wide3_completes t c s : wide3 false c0 s0 t c s -> exists t' c' s', wide3 false c0 s0 (t ++ t') c' s' /\ finished_well (t ++ t') c' s'.
Proof.
  intros C. pose proof (wide3_ends _ _ _ _ C) as A. remember (t,c,s) as x eqn:E. revert t c s C E. induction A as [x _ IH]. intros t c s C ->.
  destruct (wide3_done _ _ _ C) as [([[t1 c1] s1] & O)|F]; [|exists [],c,s; rewrite app_nil_r; auto].
  destruct (IH _ O _ _ _ (moved3_wide _ _ _ _ _ _ _ C O) eq_refl) as (t' & c' & s' & C' & F). assert (T : exists z, t1 = t ++ z) by (inversion O; subst; eauto). destruct T as (z & ->).
  exists (z ++ t'),c',s'. rewrite app_assoc. auto.
Qed.
(** The same for a schedule without end, in which the user and the operator
    act as often as they like, if the transport is never held up for ever. *)
Definition wide_schedule (f : nat -> history * conn3 * conn3) := f 0 = ([],c0,s0) /\ (forall n, f (S n) = f n \/ wished3 (f n) (f (S n)) \/ moved3 false (f n) (f (S n))) /\
  forall n, (exists y, moved3 false (f n) y) -> exists m, n <= m /\ moved3 false (f m) (f (S m)).
Theorem wide_finishes f : wide_schedule f -> exists n, let '(t,c,s) := f n in wide3 false c0 s0 t c s /\ finished_well t c s.
Proof.
  intros (F0 & Fs & Ff). assert (C : forall n, let '(t,c,s) := f n in wide3 false c0 s0 t c s).
  { induction n as [|n IH]; [rewrite F0; constructor|]. destruct (Fs n) as [->|O]; [exact IH|]. destruct (f n) as [[t c] s], (f (S n)) as [[t' c'] s']. destruct O as [O|O]; [exact (wished3_wide _ _ _ _ _ _ _ IH O)|exact (moved3_wide _ _ _ _ _ _ _ IH O)]. }
  set (mv := fun n => all_moves (fst (fst (f n)))). assert (Mo : forall n, mv n <= mv (S n) /\ (moved3 false (f n) (f (S n)) -> mv (S n) = S (mv n))).
  { intros n. unfold mv. destruct (Fs n) as [E|O]; [rewrite E; split; [lia|]; destruct (f n) as [[t c] s]; intros O; pose proof (moved3_more _ _ _ _ _ _ _ O); lia|]. destruct (f n) as [[t c] s], (f (S n)) as [[t' c'] s']. cbn [fst].
    split; [|apply moved3_more]. destruct O as [O|O]; [rewrite (wished3_same _ _ _ _ _ _ O); lia|rewrite (moved3_more _ _ _ _ _ _ _ O); lia]. }
  assert (Le : forall n m, n <= m -> mv n <= mv m) by (induction 1 as [|m _ IH]; [lia|]; pose proof (proj1 (Mo m)); lia).
  assert (Bd : forall n, mv n <= wide_limit) by (intros n; unfold mv; pose proof (C n) as X; destruct (f n) as [[t c] s]; exact (wide3_bounded _ _ _ _ X)).
  assert (G : forall k n, wide_limit - mv n < k -> exists n, let '(t,c,s) := f n in wide3 false c0 s0 t c s /\ finished_well t c s); [|exact (G (S wide_limit) 0 ltac:(lia))].
  induction k as [|k IH]; intros n L; [lia|]. pose proof (C n) as Cn. destruct (f n) as [[t c] s] eqn:En. destruct (wide3_done _ _ _ Cn) as [Y|D]; [|exists n; rewrite En; auto]. rewrite <- En in Y. destruct (Ff n Y) as (m & Lm & O).
  apply (IH (S m)). pose proof (proj2 (Mo m) O). pose proof (Le _ _ Lm). pose proof (Bd (S m)). lia.
Qed.
(** A request that nobody takes back or declines, and that is below the
    number in the GOAWAY if there is one, has its answer in the end. *)
Theorem wide3_served t c s k j : wide3 false c0 s0 t c s -> c_life c = Finished3 -> nth_error jobs k = Some j -> ~ cause t s (stream_of k) -> nth_error (outcomes c) k = Some (stream_of k,right3 here there j).
Proof.
  intros C F N Nc. destruct (client3_settled _ _ _ C F) as (S & _). destruct (S _ _ N) as (x & O & Nl & Fa). rewrite O. do 2 f_equal. pose proof (wide3_holds here _ _ _ Oc _ _ _ _ C) as W.
  destruct Fa as [E|[E|[(_ & X)|(_ & [(_ & X)|(_ & n & _ & X & L)])]]]; [contradiction|exact E|exfalso..].
  - apply Nc. now left.
  - apply Nc. exact (proj2 (proj2 (w3_refused _ _ _ _ _ _ _ _ W _ _ X))).
  - apply Nc. right. right. eauto.
Qed.
End Through.
