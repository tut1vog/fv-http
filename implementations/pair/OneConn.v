(** * IV1272 (file OneConn): exchanges one after another on a connection are
      an execution of [TRMade1.RRun]

    [xch] is one exchange: a request with its text, the responses to it with
    their texts, and if the connection ends after it.  [Talk px xs]: each text
    is one of RFC 9112, and where another exchange follows both ends may keep
    the connection.

    - [talk_run]: the texts, sent and read in that order, are an execution of
      the connection of HF ([HFXRun.XRun]);
    - [talk_spoken]: with whom each octet was made for and used for, they are
      one of [TRMade1.RRun], in which a response is known to its end before its
      first octet is written.  [Shown] says what is on it: these messages at
      these places, and nothing else.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets QARead TRBook TRHop TRMade1.
From IVDelta Require Import DeltaPath DeltaSerial.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The exchanges *)
Record xch := Xch { x_req : request; x_u : bytes; x_l : list item; x_e : bool }.
Definition x_qu (x : xch) := (x_req x, x_u x).
Definition asks (xs : list xch) : list qinst := qins 0 0 (map x_qu xs).
Definition says_ (xs : list xch) : list rinst := gins 0 0 (map x_l xs).
Definition fin_of (g : rinst) : bool := 200 <=? rsp_status (ri_rsp g).
(** One exchange: strict texts, and, if the connection goes on after it, both
    ends may keep it. *)
Definition Spoke (px : bool) (q : request) (u : bytes) (l : list item) (e : bool) : Prop :=
  exists cl k, ReqOctets strict u q cl /\ Group (req_method q) l k /\ (e = false -> cl = false /\ ReqPersists px q /\ k = CKeep).
Inductive Talk (px : bool) : list xch -> Prop :=
| Tk_nil : Talk px []
| Tk_snoc xs x : Talk px xs -> Forall (fun y => x_e y = false) xs -> Spoke px (x_req x) (x_u x) (x_l x) (x_e x) -> Talk px (xs ++ [x]).
(** For each octet of the responses, the exchange it is in. *)
Fixpoint lab (i : nat) (ll : list (list item)) : list nat := match ll with [] => [] | l :: ll => repeat i (len (gtext l)) ++ lab (S i) ll end.
Lemma lab_app i l m : lab i (l ++ m) = lab i l ++ lab (i + len l) m.
Proof. revert i. induction l as [|x l IH]; intros i; cbn; [now rewrite Nat.add_0_r|]. now rewrite IH, <- app_assoc, <- Nat.add_succ_comm. Qed.
Lemma lab_len i ll : len (lab i ll) = len (gtexts ll).
Proof. revert i. induction ll as [|l ll IH]; intros i; cbn; [reflexivity|]. unfold gtexts in *. cbn. now rewrite !length_app, repeat_length, IH. Qed.

(** ** What is read off each event, one after another *)
Fixpoint along (P : book -> Prop) (b : book) (c : list xev) : Prop := P b /\ match c with [] => True | e :: c => along P (enter b e) c end.
Lemma along_app P c c' : forall b, along P b c -> along P (fold_left enter c b) c' -> along P b (c ++ c').
Proof. induction c as [|e c IH]; intros b A B; [exact B|]. destruct A as (A0 & A1). split; [exact A0|exact (IH _ A1 B)]. Qed.
Lemma along_at P c1 c2 : forall b, along P b (c1 ++ c2) -> P (fold_left enter c1 b).
Proof. induction c1 as [|e c IH]; intros b A; [destruct c2; exact (proj1 A)|exact (IH _ (proj2 A))]. Qed.
Lemma along_imp (P P' : book -> Prop) c : (forall b, P b -> P' b) -> forall b, along P b c -> along P' b c.
Proof. intros I. induction c as [|e c IH]; intros b (A & B); (split; [auto|]); [exact B|exact (IH _ B)]. Qed.
Fixpoint rdy (src : nat -> option nat) (nb nw : nat) (c : list xev) : Prop := match c with [] => True | e :: c =>
  (forall v p j, e = XsWrite v -> nw <= p < nw + len v -> src p = Some j -> j < nb) /\ rdy src (nb + len (ev_begun e)) (nw + wrote_ [e]) c end.
Lemma rdy_app src c c' : forall nb nw, rdy src nb nw (c ++ c') <-> rdy src nb nw c /\ rdy src (nb + len (begun c)) (nw + wrote_ c) c'.
Proof.
  induction c as [|e c IH]; intros nb nw; [cbn; rewrite !Nat.add_0_r; tauto|]. rewrite (wrote_app [e] c : wrote_ (e :: c) = _). cbn [app rdy]. rewrite IH. unfold begun. cbn [flat_map]. rewrite length_app, !Nat.add_assoc. tauto.
Qed.
Lemma rdy_ready src c : rdy src 0 0 c -> Ready src c.
Proof. intros H c1 v c2 p j -> L E. apply rdy_app in H as (_ & (H & _)). exact (H v p j eq_refl L E). Qed.
Lemma rdy_quiet src c : Forall (fun e => forall v, e <> XsWrite v) c -> forall nb nw, rdy src nb nw c.
Proof. induction 1 as [|e c N _ IH]; intros nb nw; [exact I|]. split; [intros v p j ->; destruct (N v eq_refl)|apply IH]. Qed.

Definition whole_at (y : qinst) : nat * nat * bool := (qi_at y, len (qi_text y), true).
Record Read_so (ql : list (request * bytes)) (m : nat) (b : book) : Prop := {
  rs_pos : bk_pos b = len (qtext (firstn m ql));
  rs_got : bk_got b = map whole_at (qins 0 0 (firstn m ql));
  rs_at : bk_at b = false }.
Definition Good_book ql (b : book) : Prop := exists m, m <= len ql /\ Read_so ql m b.
Definition still_b (e : xev) : Prop := match e with XsHead _ _ | XsTake _ _ _ _ _ _ | XsPass _ _ _ => False | _ => True end.
Lemma still_so ql m e b : still_b e -> Read_so ql m b -> Read_so ql m (enter b e).
Proof. intros S [A B C]. destruct b, e; try contradiction S; split; cbn in *; assumption. Qed.
Lemma still_along ql m c : Forall still_b c -> forall b, Read_so ql m b -> along (Read_so ql m) b c /\ Read_so ql m (fold_left enter c b).
Proof. induction 1 as [|e c S _ IH]; intros b R; [repeat split; apply R|]. pose proof (still_so _ _ _ _ S R) as R'. destruct (IH _ R') as (A & B). split; [split; assumption|exact B]. Qed.
Lemma take_so ql q u b x a m0 b0 : Read_so ql (len ql) b -> u <> [] -> a = len (qtext ql) -> Read_so (ql ++ [(q, u)]) (len (ql ++ [(q, u)])) (enter b (XsTake x (Took q) a (a + len u) m0 b0)).
Proof.
  intros [A B C] Ne ->. destruct b as [i p g en w bk]. cbn in A, B, C. subst p g w. rewrite !firstn_all in *. assert (L : len u <> 0) by (destruct u; [congruence|cbn; lia]).
  cbn [enter]. replace (_ <? _) with true by (symmetry; apply Nat.ltb_lt; lia). split; cbn [bk_pos bk_got bk_at]; [|rewrite firstn_all, qins_app, map_app; cbn; f_equal; unfold whole_at; cbn; do 2 f_equal; f_equal; lia|reflexivity].
  rewrite firstn_all. unfold qtext. rewrite map_app, concat_app, length_app. cbn. rewrite app_nil_r. reflexivity.
Qed.
Lemma so_more ql x m b : m <= len ql -> Read_so ql m b -> Read_so (ql ++ [x]) m b.
Proof. intros L [A B C]. assert (E : firstn m (ql ++ [x]) = firstn m ql) by (rewrite firstn_app; replace (m - len ql) with 0 by lia; now rewrite app_nil_r). split; rewrite ?E; assumption. Qed.

Definition filed (g : rinst) : nat * nat * nat * bool * bool := (ri_group g, ri_at g, stop g, fin_of g, false).
Definition given (g : rinst) : rinst * bool * bool := (g, fin_of g, false).
Lemma marks_group i a m l k : Group m l k -> marks false (gnews i a l) = map given (gnews i a l).
Proof.
  unfold gnews. intros G. revert a. generalize 0 as o. induction G as [r u k _ _ L _ _|r u l k _ I _ _ G IH]; intros o a; cbn [map fst snd insts].
  - cbn [marks map]. unfold given, fin_of. cbn [ri_rsp]. now rewrite (proj2 (Nat.leb_le _ _) L).
  - specialize (IH (S o) (a + len u)). apply interim_range in I. pose proof (group_len _ _ _ G) as N. destruct l as [|[r1 u1] l]; [congruence|]. cbn [map fst snd insts] in *.
    change (marks false (?g :: ?h :: ?gs)) with ((g, false, false) :: marks false (h :: gs)). cbn [map]. rewrite <- IH. f_equal. unfold given, fin_of. cbn [ri_rsp]. now rewrite (proj2 (Nat.leb_gt _ _)) by lia.
Qed.
Lemma files_read i l m0 m1 : switched m0 = false -> switched m1 = false -> forall a o, files_ (read_ev i a l m0 m1) = map filed (insts i o a (map fst l) (map snd l)).
Proof.
  intros S0 S1. induction l as [|[r u] l IH]; intros a o; [reflexivity|]. cbn [read_ev map fst snd insts]. cbv zeta. unfold files_ in *. cbn [flat_map ev_files app]. rewrite (IH _ (S o)). f_equal. unfold filed, stop, fin_of. cbn [ri_group ri_at ri_text ri_rsp]. f_equal. destruct (200 <=? rsp_status r); assumption.
Qed.
Lemma read_plain i l m0 m1 : forall a, Forall still_b (read_ev i a l m0 m1) /\ Forall (fun e => forall v, e <> XsWrite v) (read_ev i a l m0 m1) /\ gives_ (read_ev i a l m0 m1) = [] /\ begun (read_ev i a l m0 m1) = [] /\ outs ToClient (read_ev i a l m0 m1) = [].
Proof. induction l as [|[r u] l IH]; intros a; cbn [read_ev]; [repeat split; constructor|]. cbv zeta. destruct (IH (a + len u)) as (A & B & C & D & E0). split; [constructor; [exact I|exact A]|]. split; [constructor; [discriminate|exact B]|]. split; [exact C|]. split; [exact D|exact E0]. Qed.
Lemma after_plain q k : k <> CTunnel -> switched (after q k) = false.
Proof. destruct k; [intros _|reflexivity|congruence]. cbn. unfold after_final. destruct (says_close _); reflexivity. Qed.

(** ** The execution of the connection *)
Record Told (xs : list xch) (c : list xev) : Prop := {
  td_begun : begun c = asks xs;
  td_outs : outs ToClient c = gtexts (map x_l xs);
  td_gives : gives_ c = map given (says_ xs);
  td_files : files_ c = map filed (says_ xs);
  td_book : along (Good_book (map x_qu xs)) book0 c /\ Read_so (map x_qu xs) (len xs) (book_of c);
  td_rdy : rdy (nth_error (lab 0 (map x_l xs))) 0 0 c }.
Section RUN.
Variables (c : ccfg) (d : scfg).
Hypotheses (Pc : c_persist c = true) (Pd : k_persist d = true) (Lv : k_lv d = Must).
Lemma path_run b l b' : Path c d b l b' -> forall t, XRun c d t b -> XRun c d (t ++ l) b'.
Proof. induction 1 as [b|b e b1 l b2 S _ IH]; intros t R; [now rewrite app_nil_r|]. change (e :: l) with ([e] ++ l). rewrite app_assoc. apply IH. exact (XR_step _ _ _ _ _ _ R S). Qed.
Lemma told_snoc xs t q u l e b cl k : Told xs t -> u <> [] -> Group (req_method q) l k ->
  Told (xs ++ [Xch q u l e]) (t ++ trip (len xs) (len (qtext (map x_qu xs))) (len (gtexts (map x_l xs))) q u b cl l (if says_close (req_fields q) then MQuiet else MSend) (after q k)).
Proof.
  intros [Sb So Gv Fl [Bk Be] Rd] Ne G. set (n := len xs). set (o := len (qtext (map x_qu xs))). set (a := len (gtexts (map x_l xs))). set (m0 := if says_close _ then _ else _). assert (S0 : switched m0 = false) by (unfold m0; destruct (says_close _); reflexivity).
  pose proof (after_plain q k (group_open _ _ _ G)) as S1. destruct (read_plain n l m0 (after q k) a) as (P1 & P2 & P3 & P4 & P5).
  assert (Lx : forall T (f : xch -> T), len (map f xs) = n) by (intros; apply length_map).
  assert (Gm : says_ (xs ++ [Xch q u l e]) = says_ xs ++ gnews n a l).
  { unfold says_. rewrite map_app, gins_app, Lx. cbn. now rewrite app_nil_r. }
  assert (Lb : lab 0 (map x_l (xs ++ [Xch q u l e])) = lab 0 (map x_l xs) ++ repeat n (len (gtext l))) by (rewrite map_app, lab_app, Lx; cbn; now rewrite app_nil_r).
  assert (La : len (lab 0 (map x_l xs)) = a) by apply lab_len.
  split.
  - unfold begun, asks in *. rewrite flat_map_app, Sb, map_app, qins_app, Lx. cbn [Nat.add]. f_equal. unfold trip, ask_ev, answer_ev. cbn [flat_map ev_begun app]. cbn. f_equal. exact P4.
  - unfold gtexts in *. unfold outs in *. rewrite flat_map_app, So, !map_app, concat_app. f_equal. unfold trip, ask_ev, answer_ev, outs in *. cbn [flat_map app]. cbn. now rewrite P5.
  - unfold gives_. rewrite flat_map_app. change (flat_map ev_gives t) with (gives_ t). rewrite Gv, Gm, map_app. f_equal. unfold trip, ask_ev, answer_ev. cbn [flat_map ev_gives app]. change (flat_map ev_gives (read_ev n a l m0 (after q k))) with (gives_ (read_ev n a l m0 (after q k))). rewrite P3, app_nil_r. exact (marks_group _ _ _ _ _ G).
  - unfold files_. rewrite flat_map_app. change (flat_map ev_files t) with (files_ t). rewrite Fl, Gm, map_app. f_equal. unfold trip, ask_ev, answer_ev. cbn [flat_map ev_files app]. exact (files_read n l m0 (after q k) S0 S1 a 0).
  - assert (Le : len xs = len (map x_qu xs)) by (now rewrite Lx). assert (Em : map x_qu (xs ++ [Xch q u l e]) = map x_qu xs ++ [(q, u)]) by (now rewrite map_app). set (QL := map x_qu xs) in *. rewrite Em. rewrite Le in Be.
    assert (E3 : trip n o a q u b cl l m0 (after q k) = [XcStart n q u o; XcWrite u; XsArrive u] ++ XsTake n (Took q) o (o + len u) (if b then Halted else Reading) b :: ([answer_ev n a l cl; XsWrite (gtext l); XcArrive (gtext l)] ++ read_ev n a l m0 (after q k))) by reflexivity.
    assert (Q0 : Read_so (QL ++ [(q, u)]) (len QL) (book_of t)) by (exact (so_more _ _ _ _ (le_n _) Be)).
    destruct (still_along (QL ++ [(q, u)]) (len QL) [XcStart n q u o; XcWrite u; XsArrive u] ltac:(repeat constructor) _ Q0) as (A1 & A2).
    destruct (still_along QL (len QL) [XcStart n q u o; XcWrite u; XsArrive u] ltac:(repeat constructor) _ Be) as (_ & A2').
    pose proof (take_so QL q u _ n o (if b then Halted else Reading) b A2' Ne eq_refl) as Q1.
    destruct (still_along (QL ++ [(q, u)]) (len (QL ++ [(q, u)])) ([answer_ev n a l cl; XsWrite (gtext l); XcArrive (gtext l)] ++ read_ev n a l m0 (after q k)) ltac:(apply Forall_app; split; [repeat constructor|exact P1]) _ Q1) as (A3 & A4).
    assert (G1 : forall m b1, m <= len (QL ++ [(q, u)]) -> Read_so (QL ++ [(q, u)]) m b1 -> Good_book (QL ++ [(q, u)]) b1) by (intros m b1 L1 R1; exists m; auto).
    assert (Lq : len (QL ++ [(q, u)]) = S (len QL)) by (rewrite length_app; cbn; lia).
    rewrite E3. split.
    + apply along_app; [refine (along_imp _ _ _ _ _ Bk); intros b1 (m & Lm & R1); apply (G1 m); [lia|exact (so_more _ _ _ _ Lm R1)]|]. change (fold_left enter t book0) with (book_of t). apply along_app; [refine (along_imp _ _ _ _ _ A1); intros b1; apply G1; lia|].
      split; [apply (G1 (len QL)); [lia|exact A2]|]. refine (along_imp _ _ _ _ _ A3). intros b1. apply G1. lia.
    + unfold book_of. rewrite fold_left_app. change (fold_left enter t book0) with (book_of t). rewrite fold_left_app. cbn [fold_left]. replace (len (xs ++ [Xch q u l e])) with (len (QL ++ [(q, u)])) by (rewrite Lq, <- Le, length_app; cbn; lia). exact A4.
  - assert (Wt : wrote_ t = a) by (unfold wrote_; now rewrite So). assert (Bt : len (begun t) = n) by (rewrite Sb; unfold asks; rewrite <- (length_map qi_num); generalize 0 at 2; generalize 0; rewrite <- (Lx _ x_qu); generalize (map x_qu xs); clear; induction l as [|[] l IH]; intros; cbn; auto).
    apply rdy_app. rewrite Lb, Wt, Bt. cbn [Nat.add]. split.
    + assert (Ou : forall c0 nb nw, nw + wrote_ c0 <= a -> rdy (nth_error (lab 0 (map x_l xs))) nb nw c0 -> rdy (nth_error (lab 0 (map x_l xs) ++ repeat n (len (gtext l)))) nb nw c0).
      { induction c0 as [|e0 c0 IH]; intros nb nw Le H; [exact I|]. destruct H as (H1 & H2). rewrite (wrote_app [e0] c0 : wrote_ (e0 :: c0) = _) in Le. split; [|apply IH; [lia|exact H2]]. intros v p j Ev Lp E. rewrite nth_error_app1 in E; [exact (H1 v p j Ev Lp E)|]. rewrite La. subst e0. unfold wrote_ at 1 in Le. unfold outs in Le. cbn in Le. rewrite app_nil_r in Le. lia. }
      apply Ou; [cbn; lia|exact Rd].
    + unfold trip, ask_ev, answer_ev. cbn [app rdy]. repeat (split; [discriminate|]). split; [|split; [discriminate|apply rdy_quiet; exact P2]].
      intros v p j [= <-] Lp E. unfold wrote_, outs in Lp. cbn in Lp |- *. rewrite nth_error_app2 in E by (rewrite La; lia). apply nth_error_In, repeat_spec in E. lia.
Qed.
Theorem talk_run xs : Talk (k_proxy d) xs -> exists t b, XRun c d t b /\ Told xs t /\
  (Forall (fun x => x_e x = false) xs -> exists got said, b = (restK (gtexts (map x_l xs)) (qtext (map x_qu xs)) (map x_req xs) got, restS (gtexts (map x_l xs)) (qtext (map x_qu xs)) (map x_req xs) said)).
Proof.
  induction 1 as [|xs x T (t & b0 & R & To & Re) O (cl & k & U & G & Ed)].
  - exists [], jfresh. split; [constructor|]. split; [|intros _; exists [], []; reflexivity]. split; try reflexivity; [split; [split; [|exact I]|split; reflexivity]].
    exists 0. split; [lia|split; reflexivity].
  - destruct (Re O) as (gd & wd & ->). destruct x as [q u l e]. cbn [x_req x_u x_l x_e] in *.
    set (A := gtexts (map x_l xs)) in *. set (Oo := qtext (map x_qu xs)) in *. assert (Lq : len (map x_req xs) = len xs) by apply length_map.
    assert (Cd : e = false -> cl = false /\ ReqPersists (k_proxy d) q) by (intros Q; destruct (Ed Q) as (? & ? & _); auto).
    assert (Ne : u <> []) by (intros ->; destruct U as (_ & U); exact (no_req_nil _ _ _ _ (U []))).
    set (m0 := if says_close (req_fields q) then MQuiet else MSend).
    assert (P : Path c d (restK A Oo (map x_req xs) gd, restS A Oo (map x_req xs) wd) (trip (len xs) (len Oo) (len A) q u e e l m0 (after q k)) (doneK A Oo (map x_req xs) gd q u l k, doneS A Oo (map x_req xs) wd q u l e e)).
    { unfold trip. rewrite <- Lq. eapply PA_cons; [exact (start_step c d Pc _ _ _ _ _ _ _ _ U)|]. eapply path_app; [exact (ask_path c d _ _ _ _ _ _ _ _ _ U Cd)|]. eapply PA_cons.
      - eapply (answer_step c d Pd Lv _ _ _ _ _ _ _ _ _ _ e G); [|auto]. intros ->. destruct e; [reflexivity|]. destruct (Ed eq_refl) as (_ & _ & Q). discriminate Q.
      - exact (reply_path c d _ _ _ _ _ _ _ _ _ _ _ G). }
    eexists _, _. split; [exact (path_run _ _ _ P _ R)|]. split; [exact (told_snoc _ _ _ _ _ _ _ _ _ To Ne G)|].
    intros F0. apply Forall_app in F0 as (_ & F0). inversion F0 as [|? ? E0]; subst. cbn in E0. subst e. destruct (Ed eq_refl) as (_ & Rq & ->). apply persists_close in Rq.
    destruct (done_rest A Oo (map x_req xs) gd wd q u l Rq) as (Q1 & Q2). rewrite Q1, Q2. do 2 eexists. rewrite !map_app. unfold A, Oo, gtexts, qtext. rewrite !map_app, !concat_app. cbn. now rewrite !app_nil_r.
Qed.
End RUN.

(** ** As an execution of [TRMade1.RRun]
    The server makes each octet for the request of the exchange that it is
    in, and the client uses it for that one. *)
Definition uses (src : nat -> option nat) (l : list nat) : list rev1 := flat_map (fun p => match src p with Some n => [RTake p n] | None => [] end) l.
Definition whose_ (xs : list xch) (p : nat) : option nat := nth_error (lab 0 (map x_l xs)) p.
Definition spoken (xs : list xch) (c : list xev) : list rev1 := lift (whose_ xs) c ++ uses (whose_ xs) (seq 0 (wrote_ c)).
Lemma uses_none src l : TRMade1.conn (uses src l) = [] /\ labels (uses src l) = [] /\ makes (uses src l) = [].
Proof. unfold uses. induction l as [|p l (A & B & C)]; [repeat split|]. cbn [flat_map]. rewrite conn_app, labels_app, makes_app, A, B, C. destruct (src p); repeat split. Qed.
Lemma uses_in src l p n : In (RTake p n) (uses src l) <-> In p l /\ src p = Some n.
Proof.
  unfold uses. rewrite in_flat_map. split; [intros (q & I & H); destruct (src q) eqn:E; [destruct H as [[= <- <-]|[]]; auto|destruct H]|intros (I & E)]. exists p. rewrite E. split; [exact I|left; reflexivity].
Qed.
Lemma spoken_conn xs c : TRMade1.conn (spoken xs c) = c.
Proof. unfold spoken, lift. now rewrite conn_app, lifts_conn, (proj1 (uses_none _ _)), app_nil_r. Qed.
Lemma insts_at i l o a p : a <= p < a + len (gtext l) -> exists g, In g (insts i o a (map fst l) (map snd l)) /\ ri_group g = i /\ ri_at g <= p < stop g.
Proof.
  revert o a. induction l as [|[r u] l IH]; intros o a L; [cbn in L; lia|]. unfold gtext in L. cbn [map snd concat] in L. rewrite length_app in L. cbn [map fst snd insts]. destruct (Nat.lt_ge_cases p (a + len u)) as [B|B].
  - eexists. split; [left; reflexivity|]. unfold stop. cbn. split; [reflexivity|lia].
  - destruct (IH (S o) (a + len u)) as (g & I & A); [unfold gtext; lia|]. exists g. split; [right; exact I|exact A].
Qed.
Lemma lab_at ll : forall i a p j, nth_error (lab i ll) p = Some j -> exists g, In g (gins i a ll) /\ ri_group g = j /\ ri_at g <= a + p < stop g.
Proof.
  induction ll as [|l ll IH]; intros i a p j N; [destruct p; discriminate N|]. cbn [lab gins] in *. destruct (Nat.lt_ge_cases p (len (gtext l))) as [B|B].
  - rewrite nth_error_app1 in N by (now rewrite repeat_length). apply nth_error_In, repeat_spec in N. subst j. destruct (insts_at i l 0 a (a + p) ltac:(lia)) as (g & I & A). exists g. split; [apply in_or_app; left; exact I|exact A].
  - rewrite nth_error_app2, repeat_length in N by (now rewrite repeat_length). destruct (IH _ (a + len (gtext l)) _ _ N) as (g & I & A & R). exists g. split; [apply in_or_app; right; exact I|]. split; [exact A|lia].
Qed.
Lemma insts_in i l : forall o a g, In g (insts i o a (map fst l) (map snd l)) -> ri_group g = i /\ a <= ri_at g /\ stop g <= a + len (gtext l).
Proof.
  induction l as [|[r u] l IH]; intros o a g I; [destruct I|]. unfold gtext. cbn [map fst snd concat insts] in *. rewrite length_app. destruct I as [<-|I]; [unfold stop; cbn; lia|]. destruct (IH _ _ _ I) as (A & B & C). unfold gtext in C. lia.
Qed.
Lemma at_lab ll : forall i a g p, In g (gins i a ll) -> ri_at g <= a + p < stop g -> nth_error (lab i ll) p = Some (ri_group g).
Proof.
  induction ll as [|l ll IH]; intros i a g p I L; [destruct I|]. cbn [lab gins] in *. apply in_app_or in I as [I|I].
  - destruct (insts_in _ _ _ _ _ I) as (E & A & B). rewrite nth_error_app1 by (rewrite repeat_length; lia). rewrite E. apply nth_error_repeat. lia.
  - assert (A : a + len (gtext l) <= ri_at g).
    { clear - I. revert I. generalize (S i) as j, (a + len (gtext l)) as b. induction ll as [|m ll IH]; intros j b I; [destruct I|]. cbn in I. apply in_app_or in I as [I|I]; [exact (proj1 (proj2 (insts_in _ _ _ _ _ I)))|]. pose proof (IH _ _ I). lia. }
    rewrite nth_error_app2, repeat_length by (rewrite repeat_length; lia). apply (IH _ (a + len (gtext l))); [exact I|lia].
Qed.
Lemma gins_far ll : forall i a g, In g (gins i a ll) -> stop g <= a + len (gtexts ll).
Proof.
  induction ll as [|l ll IH]; intros i a g I; [destruct I|]. unfold gtexts in *. cbn [gins map concat] in *. rewrite length_app. apply in_app_or in I as [I|I]; [pose proof (proj2 (proj2 (insts_in _ _ _ _ _ I))); lia|]. pose proof (IH _ _ _ I). lia.
Qed.
Lemma talk_leg px xs x : Talk px xs -> In x xs -> Spoke px (x_req x) (x_u x) (x_l x) (x_e x).
Proof. induction 1 as [|xs y T IH _ G]; [intros []|]. intros I. apply in_app_or in I as [I|[<-|[]]]; auto. Qed.
Lemma talk_framed px xs : Talk px xs -> forall g, In g (says_ xs) -> Framed g.
Proof.
  intros T g I. destruct (gins_in _ _ _ _ I) as (l & _ & N & J). apply nth_error_In, in_map_iff in N as (x & <- & Ix). destruct (talk_leg _ _ _ T Ix) as (cl & k & _ & G & _). destruct (group_framed _ _ _ _ G J) as (k0 & R). exists (req_method (x_req x)), k0. exact R.
Qed.
Record Shown (xs : list xch) (t : list rev1) : Prop := {
  sh_told : Told xs (TRMade1.conn t);
  sh_wrote : wrote_ (TRMade1.conn t) = len (gtexts (map x_l xs));
  sh_made : forall p j, (exists k, Octet t p k /\ Right t k j) <-> whose_ xs p = Some j;
  sh_none : forall x p, ~ Made_none t x p;
  sh_used : forall p n, Takes t p n <-> whose_ xs p = Some n }.
Section LIFT.
Variables (c : ccfg) (d : scfg).
Hypotheses (Pc : c_persist c = true) (Pd : k_persist d = true) (Lv : k_lv d = Must).
Lemma run_uses r xs t b : RRun r c d t b -> forall l, (forall p n, In p l -> whose_ xs p = Some n -> (exists i, Filed_as (TRMade1.conn t) p i) /\ Begun1 n (TRMade1.conn t)) -> RRun r c d (t ++ uses (whose_ xs) l) b.
Proof.
  intros R l. induction l as [|p l IH] using rev_ind; intros H; [cbn; now rewrite app_nil_r|]. unfold uses. rewrite flat_map_app, app_assoc. fold (uses (whose_ xs) l). assert (R1 : RRun r c d (t ++ uses (whose_ xs) l) b) by (apply IH; intros q n I; apply H, in_or_app; auto).
  cbn [flat_map]. rewrite app_nil_r. destruct (whose_ xs p) as [n|] eqn:E; [|now rewrite app_nil_r]. destruct (H p n ltac:(apply in_or_app; right; left; reflexivity) E) as (A & B). constructor; [exact R1| |]; rewrite conn_app, (proj1 (uses_none _ _)), app_nil_r; assumption.
Qed.
Theorem talk_spoken xs : Talk (k_proxy d) xs -> exists t b, RRun (std d) c d t b /\ Shown xs t.
Proof.
  intros T. destruct (talk_run c d Pc Pd Lv xs T) as (e & b & R & To & _). apply run_embeds in R. destruct (lift_run (std d) c d (whose_ xs) e b R (rdy_ready _ _ (td_rdy _ _ To))) as (Rl & Cl).
  assert (W : wrote_ e = len (gtexts (map x_l xs))) by (unfold wrote_; now rewrite (td_outs _ _ To)).
  destruct (lifts_labels (whose_ xs) e 0) as (La & Ma). destruct (uses_none (whose_ xs) (seq 0 (wrote_ e))) as (_ & Lu & Mu).
  assert (Ls : labels (spoken xs e) = seq 0 (wrote_ e)) by (unfold spoken, lift; now rewrite labels_app, La, Lu, app_nil_r).
  assert (Ms : makes (spoken xs e) = map (whose_ xs) (seq 0 (wrote_ e))) by (unfold spoken, lift; now rewrite makes_app, Ma, Mu, app_nil_r).
  assert (Oc : forall p k, Octet (spoken xs e) p k <-> k = p /\ p < wrote_ e).
  { intros p k. unfold Octet. rewrite Ls. split; [intros N; assert (L : p < wrote_ e) by (rewrite <- (length_seq (wrote_ e) 0); apply nth_error_Some; congruence); rewrite nth_error_seq in N; destruct (p <? wrote_ e); [injection N as <-; auto|discriminate N]|].
    intros (-> & L). rewrite nth_error_seq. now rewrite (proj2 (Nat.ltb_lt _ _) L). }
  assert (Mk : forall k, k < wrote_ e -> nth_error (makes (spoken xs e)) k = Some (whose_ xs k)).
  { intros k L. rewrite Ms, nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). reflexivity. }
  assert (Wh : forall p, p < wrote_ e <-> whose_ xs p <> None) by (intros p; unfold whose_; rewrite nth_error_Some, lab_len, W; reflexivity).
  exists (spoken xs e), b. split.
  - apply run_uses; [exact Rl|]. unfold TRMade1.lift in Cl. unfold lift. rewrite Cl. intros p n _ E. destruct (lab_at _ _ 0 _ _ E) as (g & I & Eg & L). split.
    + exists (ri_group g), (ri_at g), (stop g), (fin_of g), false. split; [|exact L]. rewrite (td_files _ _ To). exact (in_map filed _ _ I).
    + unfold Begun1. rewrite (td_begun _ _ To). unfold asks. destruct (gins_in _ _ _ _ I) as (l & _ & N & _). rewrite Nat.sub_0_r, Eg in N.
      assert (Q : len (qins 0 0 (map x_qu xs)) = len (map x_l xs)) by (rewrite length_map, <- (length_map x_qu); generalize 0 at 2; generalize 0; generalize (map x_qu xs); clear; induction l as [|[] l IH]; intros; cbn; auto). rewrite Q. apply nth_error_Some. congruence.
  - split.
    + rewrite spoken_conn. exact To.
    + rewrite spoken_conn. exact W.
    + intros p j. split; [intros (k & O & Rt); apply Oc in O as (-> & L); unfold Right in Rt; rewrite (Mk _ L) in Rt; congruence|]. intros E. assert (L : p < wrote_ e) by (apply Wh; congruence). exists p. split; [apply Oc; auto|]. unfold Right. now rewrite (Mk _ L), E.
    + intros x p (k & O & N). apply Oc in O as (-> & L). rewrite (Mk _ L) in N. apply Wh in L. congruence.
    + intros p n. unfold Takes, spoken. rewrite in_app_iff, uses_in, in_seq. split; [intros [H|(_ & H)]; [destruct (lift_takes _ _ _ _ H)|exact H]|]. intros E. right. split; [|exact E]. assert (L : p < wrote_ e) by (apply Wh; congruence). lia.
Qed.
End LIFT.
