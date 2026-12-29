(** * SD-2.0-IV: a history for any connection, whatever the origin reads by
      (SD2-38)

    [QARead.Run r]: the connections of HF-X with any rule [r] for reading
    requests.  Every execution of it has a history of SD-TR, built from
    its events one by one and not by way of [TRCut]:

    - [line_run]: the executions of [QARead.Run] without a response
      passed over are exactly those of the system here ([lstep]), with
      the same events; [line_happened]: and each has a history that
      happened.
    - [line_boundary]: the history has its request boundaries right
      exactly if every stretch that the origin took begins where a
      request begins, does not go beyond it, and ends where it ends if
      the origin took it for whole ([Framed]).
    - [std_orderly]: HF's own rule is among the rules allowed.

    What is asked of the rule ([Orderly]) is that it makes progress where
    a request has been begun, and, if it ever stops within one, takes no
    more after that.
    None of it says that a boundary is right. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe QARead QADiffer.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** From events to what was done *)
(** The stretches that the origin has begun to read for a request: where,
    how much, and whether it took that for all; which of them each entry
    is about; and whether it stands inside one. *)
Record line := Ln { l_eps : list (nat * nat * bool); l_eo : list (option nat); l_in : bool }.
Definition took (en : entry) : bool := match en with Took _ => true | _ => false end.
Definition refused (en : entry) : bool := match en with Refused _ _ => true | _ => false end.
Definition ends_ (en : entry) : list act := if took en then [End 0] else [].
Definition say_ (o : option nat) (n : nat) : act := match o with Some j => Say 0 j n | None => Blurt 0 n end.
Definition says_ (L : line) (i : nat) (gs : list HFXRun.rinst) : list act := map (fun g => say_ (nth i (l_eo L) None) (len (ri_text g))) gs.
Definition acts_of (s : sconn) (L : line) (e : xev) : list act := match e with
  | XcStart i _ u _ => [Write i 0 (len u)]
  | XcRead _ _ a z _ _ => [Hear 0 (z - a)]
  | XsHead _ _ => [Begin 0 1]
  | XsTake _ en a z _ _ => if l_in L then More 0 (z - a - 1) :: ends_ en else if a <? z then Begin 0 (z - a) :: ends_ en else if refused en && (0 <? len (s_in s)) then [Begin 0 1] else []
  | XsPass a z _ => if l_in L then (if a <? z then [Pass 0 (z - a - 1)] else []) else [Pass 0 (z - a)]
  | XsAnswer i gs _ | XsSwitch i gs => says_ L i gs
  | XsEarly g _ => [say_ (Some (len (l_eps L) - 1)) (len (ri_text g))]
  | _ => [] end.
Definition line_on (s : sconn) (L : line) (e : xev) : line := let (p, o, w) := L in match e with
  | XsHead _ _ => Ln (p ++ [(spos s, 1, false)]) o true
  | XsTake _ en a z _ _ => if w then Ln (removelast p ++ [(a, z - a, took en)]) (o ++ [Some (len p - 1)]) false
      else if a <? z then Ln (p ++ [(a, z - a, took en)]) (o ++ [Some (len p)]) false
      else if refused en && (0 <? len (s_in s)) then Ln (p ++ [(a, 1, false)]) (o ++ [Some (len p)]) true else Ln p (o ++ [None]) false
  | XsPass a z _ => Ln p o (w && negb (a <? z))
  | _ => L end.
Definition skips (e : xev) : bool := match e with XcSkip _ _ _ _ _ _ | XcExtra _ _ => true | _ => false end.

(** ** What is asked of the rule *)
(** Whether it ever stops within a request. *)
Definition Inside (r : rule) : Prop := (exists v q, r_head r v q) \/ exists v st a m due z, r_take r v (Refused st a) m due z.
Record Orderly (r : rule) : Prop := {
  o_head : forall v q, r_head r v q -> v_in v <> [];
  o_body : forall v q a m due z, v_mode v = Bodying q -> r_take r v a m due z -> len z < len (v_in v);
  o_pass : forall v a m due z, v_mode v = Passing \/ v_mode v = Halted -> Inside r -> ~ r_take r v a m due z;
  o_past : forall v m z, v_mode v = Passing \/ v_mode v = Halted -> r_pass r v m z -> len z < len (v_in v) \/ m = Halted;
  o_stop : forall v m z, v_mode v = Halted -> r_pass r v m z -> z = v_in v;
  o_refuse : forall v st a m due z, r_take r v (Refused st a) m due z -> len z < len (v_in v) \/ m = Passing \/ m = Halted }.
Lemma std_stops d v a m due z : v_mode v = Passing \/ v_mode v = Halted -> ~ r_take (std d) v a m due z.
Proof. intros M (R & _). destruct M as [M|M]; rewrite M in R; inversion R. Qed.
Theorem std_orderly d : Orderly (std d).
Proof.
  constructor; cbn.
  - intros v q (x1 & H & _) E. rewrite E in H. destruct (head_cut _ _ _ _ _ H) as (u & Eu & N & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. now apply N.
  - intros v q a m due z M (R & _). rewrite M in R. inversion R; subst. match goal with H : Req _ _ _ _ _ |- _ => apply req_octets in H as (u & -> & N & _) end. destruct u; [now destruct N|]. rewrite length_app. cbn. lia.
  - intros v a m due z M _ (R & _). destruct M as [M|M]; rewrite M in R; inversion R.
  - intros v m z M [(_ & P & ->)|(_ & _ & ->)]; [left|now right]. destruct (passed_by_cut _ _ _ P) as (u & -> & N & _). destruct u; [now destruct N|]. rewrite length_app. cbn. lia.
  - intros v m z M [(M' & _)|(_ & E & _)]; [congruence|exact E].
  - intros v st a m due z (R & _). inversion R; subst. match goal with D : _ \/ _ |- _ => destruct D as [[-> D]|[P ->]]; [tauto|left] end. destruct (passed_by_cut _ _ _ P) as (u & -> & N & _). destruct u; [now destruct N|]. rewrite length_app. cbn. lia.
Qed.

(** HF's reading with another length ([QADiffer.off]). *)
Theorem off_orderly d f : (forall n, 0 < n -> 0 < f n) -> Orderly (off d f).
Proof.
  intros F. destruct (std_orderly d) as [H1 H2 H3 H4 H5 H6]. constructor.
  - exact H1.
  - intros v q a m due z M (z0 & u & T & E & L). pose proof (H2 _ _ _ _ _ _ M T). pose proof (F (len (v_in v) - len z0) ltac:(lia)). rewrite E, length_app. lia.
  - intros v a m due z M _ (z0 & u & T & _). destruct (std_stops d v a m due z0 M T).
  - exact H4.
  - exact H5.
  - intros v st a m due z (z0 & u & T & E & L). destruct (H6 _ _ _ _ _ _ T) as [G|G]; [left|now right]. pose proof (F (len (v_in v) - len z0) ltac:(lia)). rewrite E, length_app. lia.
Qed.

(** ** The system *)
Section Line.
Variables (r : rule) (c : ccfg) (d : scfg).
Hypothesis Or : Orderly r.
Definition lstate : Type := (cconn * sconn) * line.
Definition l0 : lstate := (jfresh, Ln [] [] false).
Definition lstep (u : lstate) (x : turn) (u' : lstate) : Prop := exists e, QARead.Step r c d (fst u) e (fst u') /\ skips e = false /\
  x = Turn (acts_of (snd (fst u)) (snd u) e) [(0, e)] [] /\ snd u' = line_on (snd (fst u)) (snd u) e.
Theorem line_run t b : (QARead.Run r c d t b /\ forallb (fun e => negb (skips e)) t = true) <-> exists L h, URun l0 lstep (b, L) h /\ wire 0 h = t.
Proof.
  split.
  - intros [R F]. induction R as [|t b e b' R IH S]; [exists (Ln [] [] false), []; split; [constructor|reflexivity]|]. rewrite forallb_app in F. apply andb_true_iff in F as [F1 F2]. destruct (IH F1) as (L & h & U & W). cbn in F2. rewrite andb_true_r in F2. apply negb_true_iff in F2.
    eexists _, (h ++ [_]). split; [eapply Ur_more; [exact U|]; exists e; cbn [fst snd]; split; [exact S|]; split; [exact F2|]; split; reflexivity|]. rewrite wire_app, wire_one, W. reflexivity.
  - intros (L & h & U & <-). remember (b, L) as u eqn:E. replace b with (fst u) by now subst. clear E. induction U as [|u h x u' U [IH F] (e & S & K & -> & _)]; [split; [constructor|reflexivity]|]. rewrite wire_app, wire_one. cbn [on_wire tn_wire flat_map fst snd Nat.eqb app]. split; [econstructor; eassumption|]. rewrite forallb_app, F. cbn. now rewrite K.
Qed.

(** ** The history follows the execution *)
Local Abbreviation P s := (st_pipe s 0).
Definition span_ (x : nat * nat * bool) : nat * nat := fst x.
Record Inv (t : list xev) (u : lstate) (s : state) : Prop := {
  i_up : len (p_up (P s)) = len (c_out (fst (fst u))) + len (c_left (fst (fst u)));
  i_sin : len (s_in (snd (fst u))) <= len (s_all (snd (fst u)));
  i_cin : len (c_in (fst (fst u))) <= len (c_all (fst (fst u)));
  i_there : len (s_all (snd (fst u))) <= len (c_out (fst (fst u)));
  i_here : len (c_all (fst (fst u))) <= len (s_out (snd (fst u)));
  i_pos : p_pos (P s) = spos (snd (fst u)) + (if l_in (snd u) then 1 else 0);
  i_in : l_in (snd u) = true -> spos (snd (fst u)) + 1 <= len (s_all (snd (fst u))) /\ s_mode (snd (fst u)) <> Reading /\ Inside r /\ exists l, l_eps (snd u) = l ++ [(spos (snd (fst u)), 1, false)];
  i_body : forall q, s_mode (snd (fst u)) = Bodying q -> l_in (snd u) = true;
  i_eps : p_eps (P s) = map span_ (l_eps (snd u));
  i_eo : len (l_eo (snd u)) = len (s_log (snd (fst u)));
  i_num : forall i j, nth_error (l_eo (snd u)) i = Some (Some j) -> j < len (l_eps (snd u));
  i_back : len (p_back (P s)) = len (s_out (snd (fst u))) + len (s_left (snd (fst u)));
  i_hpos : p_hpos (P s) = kpos (fst (fst u));
  i_sent : sent_at 0 (st_log s) = begun_spans t;
  i_read : read_at 0 (st_log s) = read_spans t;
  i_else : forall k, k <> 0 -> sent_at k (st_log s) = [] /\ read_at k (st_log s) = [] /\ p_eps (st_pipe s k) = [];
  i_cons : forall k j x, In (Consumed k j x) (st_log s) <-> k = 0 /\ exists a m, nth_error (l_eps (snd u)) j = Some (a, m, true) /\ x = a + m }.
Lemma inv_start : Inv [] l0 start.
Proof. constructor; cbn; try reflexivity; try lia; try discriminate; try (intros; split; [auto|]; split; auto; fail). - intros [] j E; discriminate E. - intros k j x. split; [intros []|]. intros (_ & a & m & E & _). destruct j; discriminate E. Qed.
Lemma begun_spans_app t t' : begun_spans (t ++ t') = begun_spans t ++ begun_spans t'.
Proof. unfold begun_spans, begun. now rewrite flat_map_app, map_app. Qed.
Lemma read_spans_app t t' : read_spans (t ++ t') = read_spans t ++ read_spans t'.
Proof. unfold read_spans, reads_in. now rewrite flat_map_app, map_app. Qed.
(** Answers: octets on the way back, and nothing else. *)
Lemma says_play o l : forall s, (forall j, o = Some j -> j < len (p_eps (P s))) -> Forall (fun n => 0 < n) l ->
  exists s' z, play false s (map (say_ o) l) = Some s' /\ st_log s' = st_log s ++ z /\ (forall x, In x z -> exists j a b, x = Answered 0 j a b) /\ len (p_back (P s')) = len (p_back (P s)) + list_sum l /\
    p_up (P s') = p_up (P s) /\ p_pos (P s') = p_pos (P s) /\ p_eps (P s') = p_eps (P s) /\ p_hpos (P s') = p_hpos (P s) /\ forall k, k <> 0 -> st_pipe s' k = st_pipe s k.
Proof.
  induction l as [|n l IH]; intros s J F; [exists s, []; cbn; rewrite app_nil_r; repeat split; try lia; intros x []|]. inversion F as [|? ? F1 F2]; subst. cbn [map play negb orb].
  assert (D : exists s1 z, does s (say_ o n) = Some s1 /\ st_log s1 = st_log s ++ z /\ (forall x, In x z -> exists j a b, x = Answered 0 j a b) /\ len (p_back (P s1)) = len (p_back (P s)) + n /\ p_up (P s1) = p_up (P s) /\ p_pos (P s1) = p_pos (P s) /\ p_eps (P s1) = p_eps (P s) /\ p_hpos (P s1) = p_hpos (P s) /\ forall k, k <> 0 -> st_pipe s1 k = st_pipe s k).
  { destruct s as [f ou lg rd]. destruct o as [j|]; cbn [say_ does].
    - specialize (J j eq_refl). cbn [st_pipe] in J. destruct (nth_error (p_eps (f 0)) j) as [[a m]|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (proj2 (Nat.ltb_lt _ _) F1). eexists _, [_]. split; [reflexivity|]. cbn [st_pipe st_log]. rewrite !set_same. cbn. rewrite length_app, repeat_length. repeat split; auto; [intros x [<-|[]]; eauto|]. intros k N. now rewrite set_other.
    - eexists _, []. split; [reflexivity|]. cbn [st_pipe st_log]. rewrite !set_same, app_nil_r. cbn. rewrite length_app, repeat_length. repeat split; auto; [intros x []|]. intros k N. now rewrite set_other. }
  destruct D as (s1 & z & -> & L & Z & B & U & Po & Ep & Hp & El). destruct (IH s1 ltac:(intros j E; rewrite Ep; auto) F2) as (s' & z' & -> & L' & Z' & B' & U' & Po' & Ep' & Hp' & El'). exists s', (z ++ z'). split; [reflexivity|]. rewrite L', L, app_assoc. split; [reflexivity|]. split; [intros x I; apply in_app_or in I as [I|I]; auto|]. cbn [list_sum fold_right]. fold (list_sum l). rewrite B', B, U', Po', Ep', Hp'. repeat split; auto; [lia|]. intros k N. now rewrite El', El.
Qed.
Lemma flat_nil {A C} (g : A -> list C) z : (forall x, In x z -> g x = []) -> flat_map g z = [].
Proof. induction z as [|x z IH]; intros H; [reflexivity|]. cbn. rewrite (H x (or_introl eq_refl)). apply IH. intros y I. apply H. now right. Qed.
(** The rest of the invariant after an answer. *)
Lemma after_says t k s L st e s' o gs : Inv t ((k, s), L) st -> s_left s = [] -> (forall j, o = Some j -> j < len (l_eps L)) -> Forall (fun g => ri_text g <> []) gs ->
  s_all s' = s_all s -> s_in s' = s_in s -> s_log s' = s_log s -> s_out s' = s_out s -> s_left s' = text_of gs -> (s_mode s' = s_mode s \/ s_mode s' = Halted) -> begun_spans [e] = [] -> read_spans [e] = [] ->
  exists st', play false st (map (fun g => say_ o (len (ri_text g))) gs) = Some st' /\ Inv (t ++ [e]) ((k, s'), L) st'.
Proof.
  intros [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17] Le J F E1 E2 E3 E4 E5 E6 E7 E8. cbn [fst snd] in *.
  assert (F' : Forall (fun n => 0 < n) (map (fun g => len (ri_text g)) gs)) by (apply Forall_map; eapply Forall_impl; [|exact F]; intros g N; cbn in *; destruct (ri_text g); [now destruct N|cbn; lia]).
  destruct (says_play o _ st ltac:(intros j E; rewrite I9, length_map; auto) F') as (st' & z & Pl & Lg & Z & B & U & Po & Ep & Hp & El). rewrite map_map in Pl. exists st'. split; [exact Pl|].
  assert (Sz : forall k0, sent_at k0 z = [] /\ read_at k0 z = []) by (intros k0; split; apply flat_nil; intros x I; destruct (Z _ I) as (? & ? & ? & ->); reflexivity).
  assert (Sp : spos s' = spos s) by (unfold spos; now rewrite E1, E2).
  constructor; cbn [fst snd]; rewrite ?E1, ?E2, ?E3, ?E4, ?Sp; try assumption; try congruence.
  - intros W. destruct (I7 W) as (W1 & W2 & W3). split; [exact W1|]. split; [destruct E6; congruence|exact W3].
  - intros q M. destruct E6 as [E6|E6]; [apply (I8 q); congruence|congruence].
  - rewrite B, I12, Le, E5. cbn. unfold text_of. rewrite length_concat, map_map. lia.
  - rewrite Lg, begun_spans_app, E7, app_nil_r. unfold sent_at in *. now rewrite flat_map_app, (proj1 (Sz 0)), app_nil_r.
  - rewrite Lg, read_spans_app, E8, app_nil_r. unfold read_at in *. now rewrite flat_map_app, (proj2 (Sz 0)), app_nil_r.
  - intros k0 N. destruct (I16 _ N) as (H1 & H2 & H3). rewrite Lg, El by exact N. unfold sent_at, read_at in *. rewrite !flat_map_app, H1, H2, (proj1 (Sz k0)), (proj2 (Sz k0)). auto.
  - intros k0 j x. rewrite Lg, in_app_iff, I17. split; [intros [H|H]; [exact H|destruct (Z _ H) as (? & ? & ? & Q); discriminate Q]|auto].
Qed.
(** An event that has no part in the account. *)
Lemma after_none t k s L st e k' s' : Inv t ((k, s), L) st -> acts_of s L e = [] -> line_on s L e = L -> begun_spans [e] = [] -> read_spans [e] = [] ->
  len (c_out k') + len (c_left k') = len (c_out k) + len (c_left k) -> len (s_in s') <= len (s_all s') -> len (c_in k') <= len (c_all k') -> len (s_all s') <= len (c_out k') -> len (c_all k') <= len (s_out s') ->
  spos s' = spos s -> kpos k' = kpos k -> len (s_all s) <= len (s_all s') -> (s_mode s' = s_mode s \/ s_mode s' = Halted) -> s_log s' = s_log s -> len (s_out s') + len (s_left s') = len (s_out s) + len (s_left s) ->
  Inv (t ++ [e]) ((k', s'), L) st.
Proof.
  intros [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17] _ _ E7 E8 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11. cbn [fst snd] in *.
  constructor; cbn [fst snd]; rewrite ?H6, ?H7, ?H10; try assumption; try congruence.
  - intros W. destruct (I7 W) as (W1 & W2 & W3). split; [lia|]. split; [destruct H9; congruence|exact W3].
  - intros q M. destruct H9 as [H9|H9]; [apply (I8 q); congruence|congruence].
  - rewrite begun_spans_app, E7, app_nil_r. exact I14.
  - rewrite read_spans_app, E8, app_nil_r. exact I15.
Qed.
Lemma begins_len (x y : bytes) : Begins x y -> len x <= len y.
Proof. intros (z & ->). rewrite length_app. lia. Qed.
Lemma nth_eo L i j : nth i (l_eo L) None = Some j -> nth_error (l_eo L) i = Some (Some j).
Proof. intros E. destruct (nth_error (l_eo L) i) as [o|] eqn:N; [apply (nth_error_nth _ _ None) in N; congruence|]. rewrite (nth_overflow _ _ (proj1 (nth_error_None _ _) N)) in E. discriminate E. Qed.
Lemma text_some i s gs : HFXRun.Answers s i gs -> Forall (fun g => ri_text g <> []) gs.
Proof. intros (_ & _ & _ & en & _ & C). apply cut_full in C. rewrite Forall_map in C. exact C. Qed.
Lemma eps_app p x : map span_ (p ++ [x]) = map span_ p ++ [fst x].
Proof. now rewrite map_app. Qed.
Lemma cons_app (p : list (nat * nat * bool)) a m f j a' m' : nth_error (p ++ [(a, m, f)]) j = Some (a', m', true) <-> nth_error p j = Some (a', m', true) \/ (f = true /\ j = len p /\ a' = a /\ m' = m).
Proof.
  split.
  - intros E. destruct (Nat.lt_ge_cases j (len p)) as [L|L]; [rewrite nth_error_app1 in E by exact L; now left|]. rewrite nth_error_app2 in E by exact L. destruct (j - len p) as [|q] eqn:Q; [|destruct q; discriminate E]. injection E as -> -> ->. right. repeat split. lia.
  - intros [E|(-> & -> & -> & ->)]; [rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]|]. now rewrite nth_error_app2, Nat.sub_diag by lia.
Qed.
Lemma num_app (l : list (option nat)) o i j n : (forall i j, nth_error l i = Some (Some j) -> j < n) -> (forall k, o = Some k -> k < n) -> nth_error (l ++ [o]) i = Some (Some j) -> j < n.
Proof.
  intros H K E. destruct (Nat.lt_ge_cases i (len l)) as [L|L]; [rewrite nth_error_app1 in E by exact L; eauto|]. rewrite nth_error_app2 in E by exact L. destruct (i - len l) as [|q]; [|destruct q; discriminate E]. injection E as ->. auto.
Qed.
(** The origin reads: only its own part of the account changes. *)
Lemma after_read t k s L st e s' L' st' z : Inv t ((k, s), L) st -> begun_spans [e] = [] -> read_spans [e] = [] ->
  s_all s' = s_all s -> s_out s' = s_out s -> s_left s' = s_left s -> len (s_in s') <= len (s_in s) ->
  p_up (P st') = p_up (P st) /\ p_back (P st') = p_back (P st) /\ p_hpos (P st') = p_hpos (P st) /\ (forall k, k <> 0 -> st_pipe st' k = st_pipe st k) ->
  st_log st' = st_log st ++ z -> (forall x, In x z -> exists j a, x = Began 0 j a \/ x = Consumed 0 j a) ->
  p_pos (P st') = spos s' + (if l_in L' then 1 else 0) ->
  (l_in L' = true -> spos s' + 1 <= len (s_all s') /\ s_mode s' <> Reading /\ Inside r /\ exists l, l_eps L' = l ++ [(spos s', 1, false)]) ->
  (forall q, s_mode s' = Bodying q -> l_in L' = true) -> p_eps (P st') = map span_ (l_eps L') -> len (l_eo L') = len (s_log s') ->
  (forall i j, nth_error (l_eo L') i = Some (Some j) -> j < len (l_eps L')) ->
  (forall j x, (exists a m, nth_error (l_eps L) j = Some (a, m, true) /\ x = a + m) \/ In (Consumed 0 j x) z <-> exists a m, nth_error (l_eps L') j = Some (a, m, true) /\ x = a + m) ->
  Inv (t ++ [e]) ((k, s'), L') st'.
Proof.
  intros [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17] E7 E8 E1 E2 E3 E4 (U & B & H & El) Lg Z C1 C2 C3 C4 C5 C6 C7. cbn [fst snd] in *.
  assert (Sz : forall k0, sent_at k0 z = [] /\ read_at k0 z = []) by (intros k0; split; apply flat_nil; intros x I; destruct (Z _ I) as (? & ? & [-> | ->]); reflexivity).
  constructor; cbn [fst snd]; rewrite ?U, ?B, ?H, ?E1, ?E2, ?E3; try assumption; try congruence; try lia.
  - rewrite <- E1. exact C2.
  - rewrite Lg, begun_spans_app, E7, app_nil_r. unfold sent_at in *. now rewrite flat_map_app, (proj1 (Sz 0)), app_nil_r.
  - rewrite Lg, read_spans_app, E8, app_nil_r. unfold read_at in *. now rewrite flat_map_app, (proj2 (Sz 0)), app_nil_r.
  - intros k0 N. destruct (I16 _ N) as (H1 & H2 & H3). rewrite Lg, El by exact N. unfold sent_at, read_at in *. rewrite !flat_map_app, H1, H2, (proj1 (Sz k0)), (proj2 (Sz k0)). auto.
  - intros k0 j x. rewrite Lg, in_app_iff, I17, <- C7. split.
    + intros [(-> & G)|G]; [auto|]. destruct (Z _ G) as (? & ? & [Q|Q]); [discriminate Q|]. injection Q as -> -> ->. auto.
    + intros (-> & [G|G]); auto.
Qed.
Ltac facts0 := unfold sent_at, read_at in *; rewrite ?flat_map_app; cbn [flat_map app Nat.eqb]; rewrite ?app_nil_r.
Theorem step_inv t b L st e b' : Inv t (b, L) st -> QARead.Step r c d b e b' -> skips e = false ->
  exists st', play false st (acts_of (snd b) L e) = Some st' /\ Inv (t ++ [e]) (b', line_on (snd b) L e) st'.
Proof.
  intros I (A & -> & Fa) K. destruct b as [k s]. cbn [fst snd] in *. pose proof I as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17]. cbn [fst snd] in *. unfold Asks in A. cbn [fst snd] in A.
  destruct e as [y|e|i q u a|v|i r0 a e fin m|i st0 a e fin m|a e| | |y|e|i en a e m due|i q|i q|a e m|i gs cl|i gs|g cl|v| |]; try discriminate K; cbn [server_ev] in A; destruct A as (A & Bg & _); apply begins_len in Bg; cbn [xapply kapply sapply fst snd with_mode c_all c_in c_out c_left s_all s_in s_out s_left s_log s_mode] in *;
    try (exists st; split; [reflexivity|]; replace (line_on s L _) with L by (now destruct L); apply (after_none _ _ _ _ _ _ _ _ I); cbn [acts_of line_on begun_spans read_spans]; try reflexivity; try (now destruct L); cbn [c_all c_in c_out c_left s_all s_in s_out s_left s_log s_mode]; unfold spos, kpos; cbn [xapply kapply sapply fst snd with_mode c_all c_in c_out c_left s_all s_in s_out s_left s_log s_mode]; rewrite ?length_app; try lia; auto; fail).
  - (* a request is begun *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ea & Lf & cl & U). assert (Lu : 0 < len u) by (destruct U as (N & _); destruct u; [now destruct N|cbn; lia]). rewrite Lf in I1. cbn in I1.
    destruct st as [f ou lg rd]. cbn [st_pipe st_log] in *. cbn [acts_of play negb orb does]. rewrite (proj2 (Nat.ltb_lt _ _) Lu). eexists. split; [reflexivity|]. replace (line_on s L _) with L by (now destruct L).
    constructor; cbn [fst snd xapply kapply sapply with_mode st_pipe st_log c_all c_in c_out c_left s_all s_in s_out s_left s_log s_mode]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos]; try assumption.
    + rewrite length_app, repeat_length. lia.
    + facts0. rewrite begun_spans_app. unfold begun_spans at 1. unfold sent_at in I14. rewrite I14. cbn. do 3 f_equal; [lia|]. f_equal. lia.
    + facts0. rewrite read_spans_app. unfold read_at in I15. rewrite I15. cbn. now rewrite app_nil_r.
    + intros k0 N. destruct (I16 _ N) as (H1 & H2 & H3). rewrite set_other by exact N. unfold sent_at, read_at in *. rewrite !flat_map_app, H1, H2. cbn. destruct k0; [now destruct N|]. auto.
    + intros k0 j x. rewrite in_app_iff, I17. split; [intros [H|[H|[]]]; [exact H|discriminate H]|auto].
  - (* a request written on *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (u & Lf). exists st. split; [reflexivity|]. replace (line_on s L _) with L by (now destruct L). rewrite Lf in *.
    apply (after_none _ _ _ _ _ _ _ _ I); try reflexivity; try (now destruct L); cbn [kapply fst snd c_all c_in c_out c_left]; rewrite ?Lf, ?skipn_app, ?skipn_all, ?Nat.sub_diag, ?length_app; cbn [app skipn List.length sapply]; auto; lia.
  - (* a response read *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ea & Le & _). destruct st as [f ou lg rd]. cbn [st_pipe st_log] in *. cbn [acts_of play negb orb does]. unfold kpos in Ea. rewrite (proj2 (Nat.ltb_lt _ _)), (proj2 (Nat.leb_le _ _)) by (unfold kpos in *; lia). cbn [andb]. eexists. split; [reflexivity|]. replace (line_on s L _) with L by (now destruct L).
    constructor; cbn [fst snd xapply kapply sapply with_mode st_pipe st_log c_all c_in c_out c_left s_all s_in s_out s_left s_log s_mode]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos]; try assumption.
    + rewrite length_skipn. lia.
    + unfold kpos in *. cbn [c_all c_in]. rewrite length_skipn. lia.
    + facts0. rewrite begun_spans_app. unfold sent_at in I14. rewrite I14. cbn. now rewrite app_nil_r.
    + facts0. rewrite read_spans_app. unfold read_at in I15. rewrite I15. cbn. do 3 f_equal; unfold kpos in *; [lia|]. lia.
    + intros k0 N. destruct (I16 _ N) as (H1 & H2 & H3). rewrite set_other by exact N. unfold sent_at, read_at in *. rewrite !flat_map_app, H1, H2. cbn. destruct k0; [now destruct N|]. auto.
    + intros k0 j x. rewrite in_app_iff, I17. split; [intros [H|[H|[]]]; [exact H|discriminate H]|auto].
  - (* a stretch taken *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ea & Le). unfold SAsks in A. cbn [asks] in A. destruct A as (_ & Nb & T). assert (Sp : spos s = len (s_all s) - len (s_in s)) by reflexivity.
    assert (Sk : len (skipn (e - a) (s_in s)) = len (s_in s) - (e - a)) by apply length_skipn. assert (Vm : v_mode (view s) = s_mode s /\ v_in (view s) = s_in s) by (split; reflexivity). destruct Vm as [Vm Vi].
    destruct L as [p o w]. cbn [l_eps l_eo l_in] in *. destruct st as [f ou lg rd]. cbn [st_pipe st_log] in *.
    assert (Np : forall sp', sp' = e -> spos (mkSconn (s_all s) (skipn (e - a) (s_in s)) (s_end s) (s_log s ++ [en]) m due (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)) = sp') by (intros ? ->; unfold spos; cbn [s_all s_in]; lia).
    destruct w; cbn [acts_of line_on l_in l_eps l_eo].
    + (* the one that it stands in *)
      destruct (I7 eq_refl) as (W1 & W2 & Ns & l & El). destruct (s_mode s) as [| | |q] eqn:M; [now destruct W2|destruct (o_pass _ Or _ _ _ _ _ ltac:(rewrite Vm; now left) Ns T)|destruct (o_pass _ Or _ _ _ _ _ ltac:(rewrite Vm; now right) Ns T)|].
      pose proof (o_body _ Or _ _ _ _ _ _ Vm T) as Pg. rewrite Vi in Pg. subst p. rewrite removelast_last, length_app, Nat.add_sub in *. rewrite eps_app in I9. cbn [fst] in I9.
      cbn [play negb orb does]. rewrite I9, rev_app_distr. cbn [rev app]. rewrite (proj2 (Nat.eqb_eq _ _)), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. rewrite rev_involutive.
      match goal with |- context [play false (St ?g ?o ?l ?rd0) _] => set (g1 := g) end.
      assert (Fin : exists st', play false (St g1 ou lg rd) (ends_ en) = Some st' /\ st_pipe st' = g1 /\ st_log st' = lg ++ (if took en then [Consumed 0 (len l) e] else [])).
      { unfold ends_, g1. destruct (took en); cbn [play negb orb does]; [|eexists; split; [reflexivity|]; split; [reflexivity|cbn; now rewrite app_nil_r]]. rewrite set_same. cbn [p_eps p_pos]. rewrite length_app, length_map, Nat.add_1_r. eexists. split; [reflexivity|]. split; [reflexivity|]. cbn [st_log]. do 3 f_equal. lia. }
      destruct Fin as (st' & -> & Pi & Lg). exists st'. split; [reflexivity|].
      eapply after_read; [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| | |exact Lg|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode]; rewrite ?Pi; unfold g1; rewrite ?set_same; cbn [p_up p_back p_hpos p_pos p_eps st_pipe].
      * lia.
      * repeat split; try reflexivity. intros k0 N. now rewrite set_other.
      * intros x J. destruct (took en); [destruct J as [<-|[]]; eauto|destruct J].
      * rewrite (Np e eq_refl). lia.
      * discriminate.
      * intros q0 M'. now destruct (Nb q0).
      * rewrite eps_app. cbn [fst]. do 3 f_equal; lia.
      * rewrite !length_app, I10. reflexivity.
      * intros i0 j. rewrite length_app. cbn [List.length]. apply num_app; [intros i1 j1 N; specialize (I11 _ _ N); cbn in I11; lia|intros k0 [= <-]; lia].
      * intros j x. split.
        -- intros [(a0 & m0 & N & ->)|J]; [exists a0, m0; split; [|reflexivity]; apply cons_app; apply cons_app in N as [N|(N & _)]; [now left|discriminate N]|]. destruct (took en); [|destruct J]. destruct J as [[= <- <-]|[]]. exists a, (e - a). split; [apply cons_app; auto|lia].
        -- intros (a0 & m0 & N & ->). apply cons_app in N as [N|(-> & -> & -> & ->)]; [left; exists a0, m0; split; [apply cons_app; now left|reflexivity]|right; left; f_equal; lia].
    + rewrite Nat.add_0_r in I6. destruct (Nat.ltb_spec a e) as [Lt|Lt].
      * (* begun and taken *)
        cbn [play negb orb does]. rewrite (proj2 (Nat.ltb_lt _ _)), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb].
        match goal with |- context [play false (St ?g ?o ?l ?rd0) _] => set (g1 := g) end.
        assert (Fin : exists st', play false (St g1 ou (lg ++ [Began 0 (len (p_eps (f 0))) (p_pos (f 0))]) rd) (ends_ en) = Some st' /\ st_pipe st' = g1 /\ st_log st' = lg ++ (Began 0 (len (p_eps (f 0))) (p_pos (f 0)) :: if took en then [Consumed 0 (len p) e] else [])).
        { unfold ends_, g1. destruct (took en); cbn [play negb orb does]; [|eexists; split; [reflexivity|]; split; reflexivity]. rewrite set_same. cbn [p_eps p_pos]. rewrite length_app, I9, length_map, Nat.add_1_r. eexists. split; [reflexivity|]. split; [reflexivity|]. cbn [st_log]. rewrite <- app_assoc. cbn. do 4 f_equal. lia. }
        destruct Fin as (st' & -> & Pi & Lg). exists st'. split; [reflexivity|].
        eapply after_read; [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| | |exact Lg|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode]; rewrite ?Pi; unfold g1; rewrite ?set_same; cbn [p_up p_back p_hpos p_pos p_eps st_pipe].
        -- lia.
        -- repeat split; try reflexivity. intros k0 N. now rewrite set_other.
        -- intros x [<-|J]; [eauto|]. destruct (took en); [destruct J as [<-|[]]; eauto|destruct J].
        -- rewrite (Np e eq_refl). lia.
        -- discriminate.
        -- intros q0 M'. now destruct (Nb q0).
        -- rewrite eps_app, I9. cbn [fst]. do 3 f_equal; lia.
        -- rewrite !length_app, I10. reflexivity.
        -- intros i0 j. rewrite length_app. cbn [List.length]. apply num_app; [intros i1 j1 N; specialize (I11 _ _ N); lia|intros k0 [= <-]; lia].
        -- intros j x. split.
          ++ intros [(a0 & m0 & N & ->)|[J|J]]; [exists a0, m0; split; [apply cons_app; now left|reflexivity]|discriminate J|]. destruct (took en); [|destruct J]. destruct J as [[= <- <-]|[]]. exists a, (e - a). split; [apply cons_app; auto|lia].
          ++ intros (a0 & m0 & N & ->). apply cons_app in N as [N|(-> & -> & -> & ->)]; [left; eauto|right; right; left; f_equal; lia].
      * assert (a = e) as -> by lia. rewrite Nat.sub_diag in *. cbn [skipn] in *. destruct (refused en && (0 <? len (s_in s))) eqn:Rf.
        -- (* refused where it stands *)
          apply andb_true_iff in Rf as [Rf Ne]. apply Nat.ltb_lt in Ne. destruct en as [q0|st1 m1|m1]; try discriminate Rf. cbn [play negb orb does]. rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb Nat.ltb Nat.leb]. eexists. split; [reflexivity|].
          eapply after_read; [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| | |reflexivity|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode st_pipe took]; rewrite ?set_same; cbn [p_up p_back p_hpos p_pos p_eps].
          ++ rewrite ?length_skipn; lia.
          ++ repeat split; try reflexivity. intros k0 N. now rewrite set_other.
          ++ intros x [<-|[]]; eauto.
          ++ replace (spos _) with e by (unfold spos; cbn [s_all s_in]; rewrite ?length_skipn; lia). lia.
          ++ intros _. replace (spos _) with e by (unfold spos; cbn [s_all s_in]; rewrite ?length_skipn; lia). cbn [s_all]. split; [lia|]. split; [|split; [right; eauto 8|eauto]]. destruct (o_refuse _ Or _ _ _ _ _ _ T) as [G|[-> | ->]]; [rewrite Vi in G; lia|discriminate|discriminate].
          ++ reflexivity.
          ++ rewrite eps_app, I9. cbn [fst]. do 3 f_equal; lia.
          ++ rewrite !length_app, I10. reflexivity.
          ++ intros i0 j. rewrite length_app. cbn [List.length]. apply num_app; [intros i1 j1 N; specialize (I11 _ _ N); lia|intros k0 [= <-]; lia].
          ++ intros j x. split; [intros [(a0 & m0 & N & ->)|[J|[]]]; [exists a0, m0; split; [apply cons_app; now left|reflexivity]|discriminate J]|]. intros (a0 & m0 & N & ->). apply cons_app in N as [N|(N & _)]; [left; eauto|discriminate N].
        -- (* an entry of no octets *)
          eexists. split; [reflexivity|]. eapply after_read with (z := []); [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode st_pipe st_log].
          ++ rewrite ?length_skipn; lia.
          ++ auto.
          ++ now rewrite app_nil_r.
          ++ intros x [].
          ++ replace (spos _) with e by (unfold spos; cbn [s_all s_in]; rewrite ?length_skipn; lia). lia.
          ++ discriminate.
          ++ intros q0 M'. now destruct (Nb q0).
          ++ exact I9.
          ++ rewrite !length_app, I10. reflexivity.
          ++ intros i0 j. apply num_app; [exact I11|discriminate].
          ++ intros j x. cbn. tauto.
  - (* a header section read *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Md). unfold SAsks in A. cbn [asks Reads] in A. destruct A as (_ & T). assert (Ns : Inside r) by (left; eauto). apply (o_head _ Or) in T. cbn [view v_in] in T. assert (Ln_ : 0 < len (s_in s)) by (destruct (s_in s); [now destruct T|cbn; lia]).
    destruct L as [p o w]. cbn [l_eps l_eo l_in] in *. destruct w; [destruct (I7 eq_refl) as (_ & W & _); now destruct W|]. rewrite Nat.add_0_r in I6. destruct st as [f ou lg rd]. cbn [st_pipe st_log] in *. unfold spos in I6.
    cbn [acts_of play negb orb does]. rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb Nat.ltb Nat.leb]. eexists. split; [reflexivity|]. cbn [line_on].
    eapply after_read; [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| | |reflexivity|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode st_pipe]; rewrite ?set_same; cbn [p_up p_back p_hpos p_pos p_eps].
    + lia.
    + repeat split; try reflexivity. intros k0 N. now rewrite set_other.
    + intros x [<-|[]]; eauto.
    + unfold spos. cbn [s_all s_in]. lia.
    + intros _. unfold spos. cbn [s_all s_in]. split; [lia|]. split; [discriminate|]. split; [exact Ns|eauto].
    + reflexivity.
    + rewrite eps_app, I9. cbn [fst]. now rewrite I6.
    + exact I10.
    + intros i0 j N. specialize (I11 _ _ N). rewrite length_app. lia.
    + intros j x. split; [intros [(a0 & m0 & N & ->)|[J|[]]]; [exists a0, m0; split; [apply cons_app; now left|reflexivity]|discriminate J]|]. intros (a0 & m0 & N & ->). apply cons_app in N as [N|(N & _)]; [left; eauto|discriminate N].
  - (* octets passed over *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (Ea & Le & NB). unfold SAsks in A. cbn [asks Reads] in A. destruct A as (_ & Nb & T). assert (Vm : v_mode (view s) = s_mode s /\ v_in (view s) = s_in s) by (split; reflexivity). destruct Vm as [Vm Vi].
    assert (Sk : len (skipn (e - a) (s_in s)) = len (s_in s) - (e - a)) by apply length_skipn. assert (Sp : spos s = len (s_all s) - len (s_in s)) by reflexivity.
    destruct L as [p o w]. cbn [l_eps l_eo l_in] in *. destruct st as [f ou lg rd]. cbn [st_pipe st_log] in *.
    destruct w; cbn [acts_of line_on l_in l_eps l_eo andb].
    + destruct (I7 eq_refl) as (W1 & W2 & Ns & l & El). assert (MM : s_mode s = Passing \/ s_mode s = Halted) by (destruct (s_mode s) as [| | |q]; [now destruct W2|auto|auto|now destruct (NB q)]). destruct (Nat.ltb_spec a e) as [Lt|Lt]; cbn [negb].
      * cbn [play negb orb does]. rewrite (proj2 (Nat.leb_le _ _)) by lia. eexists. split; [reflexivity|].
        eapply after_read with (z := []); [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode st_pipe st_log]; rewrite ?set_same; cbn [p_up p_back p_hpos p_pos p_eps].
        -- lia.
        -- repeat split; try reflexivity. intros k0 N. now rewrite set_other.
        -- now rewrite app_nil_r.
        -- intros x [].
        -- unfold spos. cbn [s_all s_in]. lia.
        -- discriminate.
        -- intros q M. now destruct (Nb q).
        -- exact I9.
        -- exact I10.
        -- exact I11.
        -- intros j x. cbn. tauto.
      * assert (a = e) as -> by lia. eexists. split; [reflexivity|].
        assert (Mh : m = Halted) by (destruct (o_past _ Or _ _ _ ltac:(rewrite Vm; exact MM) T) as [G|G]; [rewrite Vi, Nat.sub_diag in G; cbn in G; lia|exact G]).
        eapply after_read with (z := []); [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode st_pipe st_log].
        -- lia.
        -- auto.
        -- now rewrite app_nil_r.
        -- intros x [].
        -- unfold spos. cbn [s_all s_in]. lia.
        -- intros _. replace (spos _) with (spos s) by (unfold spos; cbn [s_all s_in]; lia). split; [exact W1|]. split; [now rewrite Mh|]. split; [exact Ns|eauto].
        -- reflexivity.
        -- exact I9.
        -- exact I10.
        -- exact I11.
        -- intros j x. cbn. tauto.
    + cbn [play negb orb does]. rewrite (proj2 (Nat.leb_le _ _)) by lia. eexists. split; [reflexivity|].
      eapply after_read with (z := []); [exact I|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|..]; cbn [xapply kapply sapply fst snd s_all s_out s_left l_eps l_eo l_in s_in s_log s_mode st_pipe st_log]; rewrite ?set_same; cbn [p_up p_back p_hpos p_pos p_eps].
      * lia.
      * repeat split; try reflexivity. intros k0 N. now rewrite set_other.
      * now rewrite app_nil_r.
      * intros x [].
      * unfold spos. cbn [s_all s_in]. lia.
      * discriminate.
      * intros q M. now destruct (Nb q).
      * exact I9.
      * exact I10.
      * exact I11.
      * intros j x. cbn. tauto.
  - (* answers *)
    cbn [xfacts fst snd] in Fa. pose proof (text_some _ _ _ Fa) as Tx. destruct Fa as (Lf & _). replace (line_on s L _) with L by (now destruct L). apply (after_says _ _ _ _ _ _ _ (nth i (l_eo L) None) gs I Lf); try reflexivity; auto.
    + intros j N. exact (I11 _ _ (nth_eo _ _ _ N)).
    + cbn [sapply s_mode]. destruct cl; auto.
  - cbn [xfacts fst snd] in Fa. pose proof (text_some _ _ _ Fa) as Tx. destruct Fa as (Lf & _). replace (line_on s L _) with L by (now destruct L). apply (after_says _ _ _ _ _ _ _ (nth i (l_eo L) None) gs I Lf); try reflexivity; auto.
    intros j N. exact (I11 _ _ (nth_eo _ _ _ N)).
  - (* an answer to the request that it is still reading *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (Lf & _ & _ & _ & _ & q & Mq & C). replace (line_on s L _) with L by (now destruct L). apply (after_says _ _ _ _ _ _ _ (Some (len (l_eps L) - 1)) [g] I Lf); try reflexivity; auto.
    + intros j [= <-]. destruct (I7 (I8 _ Mq)) as (_ & _ & _ & l & ->). rewrite length_app. cbn. lia.
    + apply cut_full in C. inversion C; subst. constructor; [assumption|constructor].
    + cbn. now rewrite app_nil_r.
    + cbn [sapply s_mode]. destruct cl; auto.
  - (* octets written *)
    cbn [xfacts fst snd] in Fa. destruct Fa as (u & Lf). exists st. split; [reflexivity|]. replace (line_on s L _) with L by (now destruct L).
    apply (after_none _ _ _ _ _ _ _ _ I); try reflexivity; try (now destruct L); cbn [sapply kapply fst snd s_all s_in s_out s_left s_mode s_log]; rewrite ?Lf, ?skipn_app, ?skipn_all, ?Nat.sub_diag, ?length_app; cbn [app skipn List.length]; auto; lia.
Qed.
(** *** Every execution has its history *)
Lemma wire_else u h : URun l0 lstep u h -> forall k, k <> 0 -> wire k h = [].
Proof. induction 1 as [|u h x u' _ IH (e & _ & _ & -> & _)]; intros k N; [reflexivity|]. rewrite wire_app, wire_one, (IH _ N). destruct k; [now destruct N|reflexivity]. Qed.
Theorem follow u h : URun l0 lstep u h -> exists s, Laid h s /\ Inv (wire 0 h) u s.
Proof.
  induction 1 as [|u h x u' U (s & La & I) (e & S & K & -> & E)]; [exists start; split; [constructor|exact inv_start]|]. destruct u as [b L], u' as [b' L']. cbn [fst snd] in *. subst L'. destruct (step_inv _ _ _ _ _ _ I S K) as (s' & P & I').
  assert (W : wire 0 (h ++ [Turn (acts_of (snd b) L e) [(0, e)] []]) = wire 0 h ++ [e]) by (rewrite wire_app, wire_one; reflexivity). exists s'. rewrite W. split; [|exact I']. apply (Ld_more _ _ (Turn (acts_of (snd b) L e) [(0, e)] []) _ La P); [|intros v []].
  intros k. destruct (Nat.eq_dec k 0) as [->|N]; [rewrite W; split; [exact (i_sent _ _ _ I')|exact (i_read _ _ _ I')]|]. destruct (i_else _ _ _ I' _ N) as (H1 & H2 & _). rewrite H1, H2.
  assert (W0 : wire k (h ++ [Turn (acts_of (snd b) L e) [(0, e)] []]) = []) by exact (wire_else _ _ (Ur_more _ _ _ _ _ (b', line_on (snd b) L e) U (ex_intro _ e (conj S (conj K (conj eq_refl eq_refl))))) k N).
  rewrite W0. split; reflexivity.
Qed.
Theorem line_happened u h : URun l0 lstep u h -> Happened h.
Proof. intros U. destruct (follow _ _ U) as (s & L & _). now exists s. Qed.
Theorem line_quiet u h : URun l0 lstep u h -> Forall quiet (deeds h) /\ convs h = [].
Proof.
  induction 1 as [|u h x u' _ [Q C] (e & _ & _ & -> & _)]; [split; [constructor|reflexivity]|]. rewrite deeds_app, deeds_one, convs_app, C. split; [|reflexivity]. apply Forall_app. split; [exact Q|]. cbn [tn_acts].
  assert (Say_ : forall i gs, Forall quiet (says_ (snd u) i gs)) by (intros i gs; unfold says_; apply Forall_map, Forall_forall; intros g _; destruct (nth i _ None); exact Logic.I).
  destruct e; cbn [acts_of]; repeat match goal with |- Forall _ (if ?q then _ else _) => destruct q | |- Forall _ (_ :: _) => constructor; [exact Logic.I|] | |- Forall _ (ends_ ?en) => unfold ends_; destruct (took en) end; auto.
Qed.

(** ** Request boundaries (SD2-38) *)
(** Every stretch that the origin has begun to take begins where a request
    of the client's begins and goes no further than it; and is all of it,
    if the origin took it for all. *)
Definition Framed (L : line) (t : list xev) : Prop := forall a m f, In (a, m, f) (l_eps L) -> exists y, In y (begun t) /\ qi_at y = a /\ m <= len (qi_text y) /\ (f = true -> m = len (qi_text y)).
Lemma sent_begun t u s : Inv t u s -> forall k a b, (exists i, In (Sent i k a b) (st_log s)) <-> k = 0 /\ exists y, In y (begun t) /\ qi_at y = a /\ b = a + len (qi_text y).
Proof.
  intros I k a b. assert (E : (exists i, In (Sent i k a b) (st_log s)) <-> In (a, b) (sent_at k (st_log s))).
  { unfold sent_at. rewrite in_flat_map. split.
    - intros (i & J). exists (Sent i k a b). split; [exact J|]. cbn. rewrite Nat.eqb_refl. now left.
    - intros (x & J & K). destruct x as [i k' a' b'| | | | | | | | |]; cbn in K; try contradiction. destruct (Nat.eqb_spec k' k) as [->|]; [|destruct K]. destruct K as [[= -> ->]|[]]. now exists i. }
  rewrite E. destruct (Nat.eq_dec k 0) as [->|N].
  - rewrite (i_sent _ _ _ I). unfold begun_spans. rewrite in_map_iff. split; [intros (y & [= <- <-] & J); eauto 6|intros (_ & y & J & <- & ->); eauto].
  - destruct (i_else _ _ _ I _ N) as (-> & _). split; [intros []|intros (-> & _); now destruct N].
Qed.
Theorem line_boundary u h s : URun l0 lstep u h -> Laid h s -> (BoundaryOK s <-> Framed (snd u) (wire 0 h)).
Proof.
  intros U La. destruct (follow _ _ U) as (s1 & L1 & I). pose proof (laid_state _ _ La) as Q. rewrite (laid_state _ _ L1) in Q. injection Q as ->. assert (R : TRGround.Run false s) by (exact (play_run _ _ _ _ (R_start false) (laid_state _ _ La))).
  assert (Ep : forall k j a m, nth_error (p_eps (st_pipe s k)) j = Some (a, m) <-> k = 0 /\ exists f, nth_error (l_eps (snd u)) j = Some (a, m, f)).
  { intros k j a m. destruct (Nat.eq_dec k 0) as [->|N].
    - rewrite (i_eps _ _ _ I), nth_error_map. destruct (nth_error (l_eps (snd u)) j) as [[[a' m'] f]|]; cbn; (split; [|intros (_ & f0 & E); try discriminate E]); [intros [= -> ->]; eauto|now injection E as -> -> _|discriminate].
    - destruct (i_else _ _ _ I _ N) as (_ & _ & ->). split; [destruct j; discriminate|intros (-> & _); now destruct N]. }
  split.
  - intros (H1 & H2 & H3) a m f J. apply In_nth_error in J as (j & J). assert (E : nth_error (p_eps (st_pipe s 0)) j = Some (a, m)) by (apply Ep; eauto). destruct (H1 _ _ _ _ E) as (i & b & S). pose proof (sent_in _ _ R _ _ _ _ S) as B. destruct (proj1 (sent_begun _ _ _ I 0 a b) (ex_intro _ i S)) as (_ & y & Y & At & ->).
    exists y. split; [exact Y|]. split; [exact At|]. split; [pose proof (H2 _ _ _ _ _ _ _ E S ltac:(lia)); lia|]. intros ->. pose proof (H3 0 j (a + m) a m i a (a + len (qi_text y)) ltac:(apply (i_cons _ _ _ I); split; [reflexivity|eauto]) E S ltac:(lia)). lia.
  - intros F. assert (G : forall k j a m, nth_error (p_eps (st_pipe s k)) j = Some (a, m) -> k = 0 /\ exists f y i, nth_error (l_eps (snd u)) j = Some (a, m, f) /\ In (Sent i 0 a (a + len (qi_text y))) (st_log s) /\ m <= len (qi_text y) /\ (f = true -> m = len (qi_text y))).
    { intros k j a m E. apply Ep in E as (-> & f & E). split; [reflexivity|]. destruct (F a m f (nth_error_In _ _ E)) as (y & Y & At & Le & Al). destruct (proj2 (sent_begun _ _ _ I 0 a (a + len (qi_text y))) ltac:(split; [reflexivity|eauto])) as (i & S). exists f, y, i. auto. }
    assert (One : forall a b i i' a' b', In (Sent i 0 a b) (st_log s) -> In (Sent i' 0 a' b') (st_log s) -> a' <= a < b' -> b' = b) by (intros a b i i' a' b' S S' Lt; pose proof (sent_in _ _ R _ _ _ _ S); destruct (sent_apart _ _ R _ _ _ _ _ _ _ S S') as [(_ & _ & Z)|[Z|Z]]; [now symmetry|lia|lia]).
    split; [|split].
    + intros k j a m E. destruct (G _ _ _ _ E) as (-> & f & y & i & _ & S & _). eauto.
    + intros k j a m i a' b E S Lt. destruct (G _ _ _ _ E) as (-> & f & y & i' & _ & S' & Le & _). pose proof (One _ _ _ _ _ _ S' S Lt). lia.
    + intros k j x a m i a' b C E S Lt. destruct (G _ _ _ _ E) as (-> & f & y & i' & N & S' & _ & Al). apply (i_cons _ _ _ I) in C as (_ & a0 & m0 & N' & ->). rewrite N in N'. injection N' as <- <- ->. rewrite (Al eq_refl). symmetry. exact (One _ _ _ _ _ _ S' S Lt).
Qed.
(** What the origin took for a request is among those stretches. *)
Theorem took_stretch u h : URun l0 lstep u h -> forall x q, In x (takes (wire 0 h)) -> tk_entry x = Took q -> tk_from x < tk_to x -> In (tk_from x, tk_to x - tk_from x, true) (l_eps (snd u)).
Proof.
  induction 1 as [|u h x0 u' U IH (e & S & K & -> & E)]; intros x q J T Lt; [destruct J|]. rewrite wire_app, wire_one in J. cbn [on_wire tn_wire flat_map fst snd Nat.eqb app] in J. unfold takes in J. rewrite flat_map_app in J. rewrite E. destruct (follow _ _ U) as (s & _ & I).
  assert (Old : In (tk_from x, tk_to x - tk_from x, true) (l_eps (snd u)) -> In (tk_from x, tk_to x - tk_from x, true) (l_eps (line_on (snd (fst u)) (snd u) e))).
  { intros G. pose proof (i_in _ _ _ I) as W. destruct (snd u) as [p o w]. cbn [l_eps l_in] in *. destruct e; cbn [line_on l_eps]; try exact G; try (apply in_or_app; now left). destruct w.
    - destruct (W eq_refl) as (_ & _ & _ & l & ->). rewrite removelast_last. cbn [l_eps]. apply in_app_or in G as [G|[G|[]]]; [apply in_or_app; now left|discriminate G].
    - destruct (_ <? _); [apply in_or_app; now left|]. destruct (_ && _); [apply in_or_app; now left|exact G]. }
  apply in_app_or in J as [J|J]; [exact (Old (IH _ _ J T Lt))|]. destruct e; cbn in J; try contradiction. destruct J as [<-|[]]. cbn [tk_entry tk_from tk_to] in *. subst en. destruct (snd u) as [p o w]. cbn [line_on took]. destruct w; [apply in_or_app; right; now left|]. rewrite (proj2 (Nat.ltb_lt _ _) Lt). apply in_or_app. right. now left.
Qed.
Corollary boundary_takes u h s : URun l0 lstep u h -> Laid h s -> BoundaryOK s -> forall x q, In x (takes (wire 0 h)) -> tk_entry x = Took q -> tk_from x < tk_to x -> exists y, In y (begun (wire 0 h)) /\ qi_at y = tk_from x /\ qi_at y + len (qi_text y) = tk_to x.
Proof.
  intros U La B x q J T Lt. destruct (proj1 (line_boundary _ _ _ U La) B _ _ _ (took_stretch _ _ U _ _ J T Lt)) as (y & Y & At & _ & Al). exists y. split; [exact Y|]. split; [exact At|]. specialize (Al eq_refl). lia.
Qed.

(** ** The gateway's way down on top of it *)
Context {B : Type}.
Variable parse : nat -> list B -> option (bool * nat).
Theorem line_core t u : Exec parse l0 lstep t u -> exists s, Laid (ups t) s /\ wire 0 (ups t) = wire 0 (base (tale_of t)) /\ (Core2F (tale_of t) <->
  (Framed (snd u) (wire 0 (ups t)) /\ TRCore.Answers s (ups t) /\ (forall k, ~ BadSwitch (wire k (ups t))) /\ EndGrounded (ups t)) /\ PutsRight s t /\ MadeRight s t /\ NamedRight s t /\ Living (tale_of t)).
Proof.
  intros X. pose proof (exec_up _ _ _ _ _ X) as U. destruct (follow _ _ U) as (s & L & _). exists s. split; [exact L|]. split; [symmetry; apply tale_wire|]. rewrite (serve_core parse _ _ line_happened line_quiet _ _ _ X L), <- (line_boundary _ _ _ U L).
  split; [intros ([U1 U2 U3 U4] & H); auto|intros ((U1 & U2 & U3 & U4) & H); split; [now constructor|exact H]].
Qed.
End Line.
