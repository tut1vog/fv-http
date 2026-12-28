(** * SD-2.0-I: a system whose request boundaries may be wrong (SD2-05)

    A client writes requests in order, an origin takes [cut j] octets for
    its [j]-th and answers.  [cut] is arbitrary.  In every execution the
    core holds exactly if every length taken is that of the request
    ([core_cut]); a wrong one is seen as soon as it is taken ([cut_seen])
    and some execution takes it ([cut_reached]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointRun TRSync TRApart TRWhen TRFacts TRCore.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Section System.
(** The requests and their octets; how many octets the origin takes as its
    [j]-th request; how long its [j]-th answer is.  Each answer is a whole response to the request that it is
    counted for. *)
Variables (job : nat -> request) (txt : nat -> bytes) (cut : nat -> nat) (rsp : nat -> response) (rtx : nat -> bytes).
Hypothesis Txt : forall i, txt i <> [].
Hypothesis Cut : forall j, 0 < cut j.
Definition rlen j := len (rtx j).
Hypothesis Rl : forall j, 0 < rlen j.
Hypothesis Rs : forall j rest, Resp rlenient false (req_method (job j)) (rtx j ++ rest) (rsp j) rest CKeep.
Hypothesis Fin : forall j, is_final (job j) (rsp j) = true.
Hypothesis Open_ : forall j, says_close (req_fields (job j)) = false.
Definition size i := len (txt i).
Fixpoint upto (f : nat -> nat) (n : nat) : nat := match n with 0 => 0 | S n => upto f n + f n end.
Record ex := Ex { x_sent : nat; x_took : nat; x_said : nat; x_got : nat }.
Inductive mv := MWrite | MTake | MSay | MRead.
(** The origin takes a request when it has the octets that it wants, and
    answers what it took, in order.  The client reads in order. *)
Inductive Step : ex -> mv -> ex -> Prop :=
| S_write a b c d : Step (Ex a b c d) MWrite (Ex (S a) b c d)
| S_take a b c d : upto cut (S b) <= upto size a -> Step (Ex a b c d) MTake (Ex a (S b) c d)
| S_say a b c d : c < b -> Step (Ex a b c d) MSay (Ex a b (S c) d)
| S_read a b c d : d < c -> d < a -> Step (Ex a b c d) MRead (Ex a b c (S d)).
Definition turn_of (e : ex) (m : mv) : turn := match m with
  | MWrite => let i := x_sent e in Turn [Write i 0 (size i)] [(0, XcStart i (job i) (txt i) (upto size i)); (0, XcWrite (txt i)); (0, XsArrive (txt i))] []
  | MTake => let j := x_took e in Turn [Begin 0 (cut j); End 0] [(0, XsTake j (HFSeq.Took (job j)) (upto cut j) (upto cut j + cut j) Reading false)] []
  | MSay => let j := x_said e in Turn [Say 0 j (rlen j)] [(0, XsWrite (rtx j)); (0, XcArrive (rtx j))] []
  | MRead => let k := x_got e in Turn [Hear 0 (rlen k)] [(0, XcRead k (rsp k) (upto rlen k) (upto rlen k + rlen k) true MSend)] [] end.
Inductive Realizes : ex -> hist -> Prop :=
| Re_start : Realizes (Ex 0 0 0 0) []
| Re_more e h m e' : Realizes e h -> Step e m e' -> Realizes e' (h ++ [turn_of e m]).

(** ** The account of an execution *)
Definition spans (f : nat -> nat) (n : nat) : list (nat * nat) := map (fun j => (upto f j, f j)) (seq 0 n).
Lemma spans_S f n : spans f (S n) = spans f n ++ [(upto f n, f n)].
Proof. unfold spans. now rewrite seq_S, map_app. Qed.
Lemma spans_len f n : len (spans f n) = n.
Proof. unfold spans. now rewrite length_map, length_seq. Qed.
Lemma spans_nth f n j a m : nth_error (spans f n) j = Some (a, m) <-> j < n /\ a = upto f j /\ m = f j.
Proof.
  split.
  - intros E. assert (L : j < n) by (rewrite <- (spans_len f n); apply nth_error_Some; now rewrite E). split; [exact L|]. unfold spans in E. rewrite nth_error_map, (nth_error_nth' _ 0), seq_nth in E by (rewrite ?length_seq; exact L). cbn in E. injection E as <- <-. auto.
  - intros (L & -> & ->). unfold spans. rewrite nth_error_map, (nth_error_nth' _ 0), seq_nth by (rewrite ?length_seq; exact L). reflexivity.
Qed.
Record Acc (e : ex) (s : state) : Prop := {
  ac_up : len (p_up (st_pipe s 0)) = upto size (x_sent e);
  ac_pos : p_pos (st_pipe s 0) = upto cut (x_took e);
  ac_eps : p_eps (st_pipe s 0) = spans cut (x_took e);
  ac_back : len (p_back (st_pipe s 0)) = upto rlen (x_said e);
  ac_hpos : p_hpos (st_pipe s 0) = upto rlen (x_got e);
  ac_heard : len (p_heard (st_pipe s 0)) = x_got e;
  ac_else : forall c, c <> 0 -> st_pipe s c = Pipe [] 0 [] [] 0 [];
  ac_sent : forall i c a b, In (Sent i c a b) (st_log s) <-> c = 0 /\ i < x_sent e /\ a = upto size i /\ b = upto size (S i);
  ac_done : forall c j x, In (Consumed c j x) (st_log s) <-> c = 0 /\ j < x_took e /\ x = upto cut (S j);
  ac_lab : forall j p, j < x_said e -> upto rlen j <= p < upto rlen j + rlen j -> nth_error (p_back (st_pipe s 0)) p = Some (slice (upto cut j) (cut j) (p_up (st_pipe s 0)));
  ac_ids : sent_ids 0 (st_log s) = seq 0 (x_sent e) }.
Definition reading k := mkReading k (rsp k) (upto rlen k) (upto rlen k + rlen k) true.
(** What is on the connection. *)
Record Wire (e : ex) (t : list xev) : Prop := {
  wr_begun : map qi_req (begun t) = map job (seq 0 (x_sent e));
  wr_in : ins ToClient t = concat (map rtx (seq 0 (x_said e)));
  wr_seen : seen t = EOpen;
  wr_reads : reads_in t = map reading (seq 0 (x_got e));
  wr_start : Start t (x_got e) (upto rlen (x_got e));
  wr_level : forall x, In x t -> forall i m, Takes x i m -> m = MSend;
  wr_none : forall x, In x t -> forall i gs, x <> XsSwitch i gs;
  wr_ends : ~ BadEnd t }.
Record Inv (e : ex) (h : hist) (s : state) : Prop := {
  in_acc : Acc e s; in_real : Actual h s; in_said : x_said e <= x_took e; in_got : x_got e <= x_said e; in_gots : x_got e <= x_sent e;
  in_out : st_out s = []; in_convs : convs h = []; in_wire : forall c, c <> 0 -> wire c h = []; in_none : forall i c x n, ~ In (Copy i c x n) (deeds h) }.
Lemma slice_first {A} a m (l l' : list A) : a + m <= len l -> slice a m (l ++ l') = slice a m l.
Proof. intros L. unfold slice. rewrite skipn_app, firstn_app, length_skipn. replace (m - (len l - a)) with 0 by lia. now rewrite app_nil_r. Qed.
Lemma concat_upto n : len (concat (map rtx (seq 0 n))) = upto rlen n.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app, concat_app, length_app, IH. cbn. now rewrite app_nil_r. Qed.
Lemma concat_from d c : d < c -> skipn (upto rlen d) (concat (map rtx (seq 0 c))) = rtx d ++ concat (map rtx (seq (S d) (c - S d))).
Proof.
  intros L. replace c with (d + S (c - S d)) at 1 by lia. rewrite seq_app, map_app, concat_app, skipn_app, (skipn_all2 (concat _)), concat_upto, Nat.sub_diag by (rewrite concat_upto; lia). reflexivity.
Qed.
Lemma bad_snoc' t e : ~ BadEnd t -> (forall i a z fin, Declares e i a z fin -> EndAt t i a z fin) -> ~ BadEnd (t ++ [e]).
Proof.
  intros N H (t1 & x & t2 & i & a & z & fin & E & D & X). destruct t2 as [|y t2 _] using rev_ind.
  - apply app_inj_tail in E as [-> ->]. exact (X (H _ _ _ _ D)).
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. apply N. exists t1, x, t2, i, a, z, fin. auto.
Qed.
Definition dull (x : xev) : Prop := (forall i m, ~ Takes x i m) /\ (forall i gs, x <> XsSwitch i gs) /\ (forall i a z fin, ~ Declares x i a z fin) /\ forall o, see o x = o.
Lemma dull_wire e e' t l : Wire e t -> Forall dull l -> reads_in l = [] -> x_got e' = x_got e -> map qi_req (begun (t ++ l)) = map job (seq 0 (x_sent e')) -> ins ToClient (t ++ l) = concat (map rtx (seq 0 (x_said e'))) -> Wire e' (t ++ l).
Proof.
  intros [W1 W2 W3 W4 W5 W6 W7 W8] F R G B I. constructor; rewrite ?G; try assumption.
  - unfold seen in *. rewrite fold_left_app, W3. clear -F. induction F as [|x l (_ & _ & _ & H) _ IH]; [reflexivity|]. cbn [fold_left]. now rewrite H.
  - unfold reads_in in *. now rewrite flat_map_app, R, app_nil_r.
  - now apply start_stays.
  - intros x J i m T. apply in_app_or in J as [J|J]; [exact (W6 _ J _ _ T)|]. rewrite Forall_forall in F. destruct (F _ J) as (H & _). destruct (H _ _ T).
  - intros x J i gs. apply in_app_or in J as [J|J]; [exact (W7 _ J _ _)|]. rewrite Forall_forall in F. destruct (F _ J) as (_ & H & _). apply H.
  - clear -W8 F. revert t W8. induction F as [|x l (_ & _ & H & _) _ IH]; intros t N; [now rewrite app_nil_r|]. change (x :: l) with ([x] ++ l). rewrite app_assoc. apply IH. apply bad_snoc'; [exact N|]. intros i a z fin D. destruct (H _ _ _ _ D).
Qed.
Ltac dull_ := repeat (apply Forall_cons; [|]); try apply Forall_nil; repeat (split; [|]); try (intros ? ? [(? & ? & ? & E_)|(? & ? & ? & E_)]; discriminate E_); try (intros; discriminate); try (intros ? ? ? ? D_; inversion D_); try (intros []; reflexivity).
Theorem wire_of e h : Realizes e h -> Wire e (wire 0 h).
Proof.
  induction 1 as [|e h m e' R IH St].
  - constructor; try reflexivity; try (intros x []); [exact St_first|]. intros (t1 & x & t2 & i & a & z & fin & E & _). destruct t1; discriminate E.
  - rewrite wire_app, wire_one. pose proof IH as [W1 W2 W3 W4 W5 W6 W7 W8]. unfold ins in W2.
    destruct St as [a b c d|a b c d L|a b c d L|a b c d L L']; cbn [turn_of tn_wire x_sent x_took x_said x_got on_wire flat_map fst snd Nat.eqb app] in *.
    + apply (dull_wire _ _ _ _ IH); [dull_|reflexivity|reflexivity| |]; cbn [x_sent x_said]; [rewrite begun_app, map_app, W1, seq_S, map_app; reflexivity|unfold ins; rewrite flat_map_app, W2; cbn; now rewrite app_nil_r].
    + apply (dull_wire _ _ _ _ IH); [dull_|reflexivity|reflexivity| |]; cbn [x_sent x_said]; [rewrite begun_app, map_app, W1; cbn; now rewrite app_nil_r|unfold ins; rewrite flat_map_app, W2; cbn; now rewrite app_nil_r].
    + apply (dull_wire _ _ _ _ IH); [dull_|reflexivity|reflexivity| |]; cbn [x_sent x_said]; [rewrite begun_app, map_app, W1; cbn; now rewrite app_nil_r|unfold ins; rewrite flat_map_app, W2, seq_S, map_app, concat_app; reflexivity].
    + assert (Rq : request_at (wire 0 h) d (job d)) by (unfold request_at; rewrite W1, nth_error_map, (nth_error_nth' _ 0) by (now rewrite length_seq); rewrite seq_nth by exact L'; reflexivity).
      assert (Fi : Fits (wire 0 h) d (upto rlen d) (upto rlen d + rlen d) (job d) (rsp d) CKeep).
      { constructor; [exact Rq| |].
        - unfold ins. rewrite W2, concat_upto. pose proof (Rl d). pose proof (concat_upto (S d)) as Z. assert (M : upto rlen (S d) <= upto rlen c). { clear -L. induction L; [lia|cbn in *; lia]. } cbn in M. lia.
        - unfold ins. rewrite W3, W2, Nat.add_comm, <- skipn_skipn, (concat_from _ _ L). unfold rlen at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app finished]. apply Rs. }
      assert (Go : Goes (wire 0 h) d (upto rlen d) (upto rlen d + rlen d) true) by (exists (job d), (rsp d), CKeep; split; [exact Fi|]; split; [now rewrite Fin|]; split; [reflexivity|apply Open_]).
      constructor; cbn [x_sent x_said x_got].
      * rewrite begun_app, map_app, W1. cbn. now rewrite app_nil_r.
      * unfold ins. rewrite flat_map_app, W2. cbn. now rewrite app_nil_r.
      * unfold seen in *. rewrite fold_left_app, W3. reflexivity.
      * unfold reads_in in *. rewrite flat_map_app, W4, seq_S, map_app. reflexivity.
      * apply St_wait. exact (St_next _ _ _ _ _ W5 Go).
      * intros x I i m T. apply in_app_or in I as [I|[<-|[]]]; [exact (W6 _ I _ _ T)|]. destruct T as [(? & ? & ? & E)|(? & ? & ? & E)]; [injection E as _ _ _ _ <-; reflexivity|discriminate E].
      * intros x I i gs. apply in_app_or in I as [I|[<-|[]]]; [exact (W7 _ I _ _)|discriminate].
      * apply bad_snoc'; [exact W8|]. intros i x z fin D. inversion D; subst. exists (wire 0 h), []. split; [now rewrite app_nil_r|]. split; [exact W5|]. eexists _, _, CKeep. split; [exact Fi|now rewrite Fin].
Qed.
Lemma size_pos i : 0 < size i.
Proof. unfold size. pose proof (Txt i). destruct (txt i); [contradiction|cbn; lia]. Qed.
Lemma upto_le f n m : n <= m -> upto f n <= upto f m.
Proof. induction 1; [lia|cbn; lia]. Qed.
Lemma upto_lt f n m : (forall i, 0 < f i) -> n < m -> upto f n < upto f m.
Proof. intros P L. pose proof (upto_le f (S n) m L). specialize (P n). cbn in *. lia. Qed.
Lemma tied_more h s x s' : Actual h s -> (forall c, exists u v, sent_at c (st_log s') = sent_at c (st_log s) ++ u /\ read_at c (st_log s') = read_at c (st_log s) ++ v /\ begun_spans (on_wire c (tn_wire x)) = u /\ read_spans (on_wire c (tn_wire x)) = v) -> Tied (st_log s') (h ++ [x]).
Proof.
  intros A H c. destruct (H c) as (u & v & E1 & E2 & E3 & E4). destruct (actual_tied _ _ A c) as [T1 T2]. rewrite wire_app, wire_one, E1, E2, T1, T2, <- E3, <- E4. unfold begun_spans, read_spans, reads_in. rewrite begun_app, flat_map_app, !map_app. auto.
Qed.
Lemma sent_at_app c l l' : sent_at c (l ++ l') = sent_at c l ++ sent_at c l'.
Proof. apply flat_map_app. Qed.
Lemma read_at_app c l l' : read_at c (l ++ l') = read_at c l ++ read_at c l'.
Proof. apply flat_map_app. Qed.
Theorem follow e h : Realizes e h -> exists s, Inv e h s.
Proof.
  induction 1 as [|e h m e' _ (s & I) St].
  - exists start. constructor; cbn; try reflexivity; try lia; [|constructor]. constructor; cbn; try reflexivity; intros; try (exfalso; lia); split; try contradiction; lia.
  - destruct I as [[A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11] A L1 L2 L3 O C W Cp].
    assert (Co : forall i c x n, ~ In (Copy i c x n) (deeds (h ++ [turn_of e m]))) by (intros i c x n I; rewrite deeds_app, deeds_one in I; apply in_app_or in I as [I|I]; [exact (Cp _ _ _ _ I)|]; destruct St; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I). destruct s as [f o l r]. cbn [st_out] in O. subst o. cbn [st_pipe st_log] in *.
    assert (Up : forall j, j < x_said e -> upto cut j + cut j <= len (p_up (f 0))). { intros j Lj. pose proof (t_pos _ _ _ (told_run _ _ (account_run _ _ A)) 0) as Po. cbn [st_pipe] in Po. pose proof (upto_le cut (S j) (x_took e) ltac:(lia)) as U. cbn [upto] in U. lia. }
    destruct St as [a b c d|a b c d L|a b c d L|a b c d L L']; cbn [x_sent x_took x_said x_got] in *.
    all: match goal with |- exists s, Inv _ (_ ++ [?x]) _ => set (xx := x) end.
    + assert (Pl : play true (St f [] l r) (tn_acts xx) = Some (St (set f 0 (Pipe (p_up (f 0) ++ repeat a (size a)) (p_pos (f 0)) (p_eps (f 0)) (p_back (f 0)) (p_hpos (f 0)) (p_heard (f 0)))) [] (l ++ [Sent a 0 (len (p_up (f 0))) (len (p_up (f 0)) + size a)]) r)).
      { cbn [xx turn_of tn_acts x_sent play true_put negb orb does]. rewrite (proj2 (Nat.ltb_lt _ _) (size_pos a)). reflexivity. }
      match type of Pl with _ = Some ?s => exists s end. constructor; [constructor| | | | | | | |]; cbn [x_sent x_took x_said x_got st_pipe st_log st_out]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard]; try assumption; try lia; try reflexivity.
      * rewrite length_app, repeat_length, A1. reflexivity.
      * intros k N. rewrite (set_other _ _ _ _ N). auto.
      * intros i k x y. rewrite in_app_iff, A8, A1. cbn [In upto]. split; [intros [(-> & Li & -> & ->)|[E|[]]]; [repeat split; lia|injection E as <- <- <- <-; repeat split; lia]|].
        intros (-> & Li & -> & ->). destruct (Nat.eq_dec i a) as [->|N]; [right; left; reflexivity|left; repeat split; lia].
      * intros k j x. rewrite in_app_iff, A9. cbn [In]. split; [intros [E|[E|[]]]; [exact E|discriminate E]|now left].
      * intros j p Lj Lp. rewrite slice_first by (now apply Up). now apply A10.
      * unfold sent_ids in *. rewrite flat_map_app, A11, seq_S. reflexivity.
      * apply (Ac_more _ _ xx _ A Pl); [|intros v []]. apply (tied_more _ _ _ _ A). intros k. cbn [st_log]. rewrite sent_at_app, read_at_app. eexists _, _. split; [reflexivity|]. split; [reflexivity|]. cbn [xx turn_of tn_wire x_sent on_wire flat_map fst snd sent_at read_at app].
        rewrite (Nat.eqb_sym 0 k). destruct (k =? 0) eqn:K; [|split; reflexivity]. cbn. rewrite A1. split; reflexivity.
      * rewrite convs_app, C. reflexivity.
      * intros k N. rewrite wire_app, wire_one, (W k N). cbn. destruct k; [congruence|reflexivity].
    + cbn [upto] in L. assert (Pl : play true (St f [] l r) (tn_acts xx) = Some (St (set f 0 (Pipe (p_up (f 0)) (p_pos (f 0) + cut b) (p_eps (f 0) ++ [(p_pos (f 0), cut b)]) (p_back (f 0)) (p_hpos (f 0)) (p_heard (f 0)))) [] ((l ++ [Began 0 (len (p_eps (f 0))) (p_pos (f 0))]) ++ [Consumed 0 (len (p_eps (f 0))) (p_pos (f 0) + cut b)]) r)).
      { cbn [xx turn_of tn_acts x_took play true_put negb orb does]. rewrite (proj2 (Nat.ltb_lt _ _) (Cut b)), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb does]. rewrite set_same. cbn [p_eps p_pos]. rewrite length_app. cbn [List.length]. rewrite Nat.add_1_r. reflexivity. }
      match type of Pl with _ = Some ?s => exists s end. constructor; [constructor| | | | | | | |]; cbn [x_sent x_took x_said x_got st_pipe st_log st_out]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard]; try assumption; try lia; try reflexivity.
      * rewrite A2. reflexivity.
      * rewrite A3, A2, spans_S. reflexivity.
      * intros k N. rewrite (set_other _ _ _ _ N). auto.
      * intros i k x y. rewrite !in_app_iff, A8. cbn [In]. split; [intros [[E|[E|[]]]|[E|[]]]; [exact E|discriminate E|discriminate E]|intros E; left; now left].
      * intros k j x. rewrite !in_app_iff, A9, A3, spans_len, A2. cbn [In upto]. split; [intros [[(-> & Lj & ->)|[E|[]]]|[E|[]]]; [repeat split; lia|discriminate E|injection E as <- <- <-; repeat split; lia]|].
        intros (-> & Lj & ->). destruct (Nat.eq_dec j b) as [->|N]; [right; left; reflexivity|left; left; repeat split; lia].
      * unfold sent_ids in *. rewrite ?flat_map_app, A11. cbn. now rewrite ?app_nil_r.
      * apply (Ac_more _ _ xx _ A Pl); [|intros v []]. apply (tied_more _ _ _ _ A). intros k. cbn [st_log]. rewrite !sent_at_app, !read_at_app. exists [], []. cbn. rewrite !app_nil_r. repeat split; destruct k; reflexivity.
      * rewrite convs_app, C. reflexivity.
      * intros k N. rewrite wire_app, wire_one, (W k N). cbn. destruct k; [congruence|reflexivity].
    + assert (Ne : nth_error (p_eps (f 0)) c = Some (upto cut c, cut c)) by (rewrite A3; apply spans_nth; auto).
      assert (Pl : play true (St f [] l r) (tn_acts xx) = Some (St (set f 0 (Pipe (p_up (f 0)) (p_pos (f 0)) (p_eps (f 0)) (p_back (f 0) ++ repeat (slice (upto cut c) (cut c) (p_up (f 0))) (rlen c)) (p_hpos (f 0)) (p_heard (f 0)))) [] (l ++ [Answered 0 c (len (p_back (f 0))) (len (p_back (f 0)) + rlen c)]) (r ++ [((0, (len (p_back (f 0)), len (p_back (f 0)) + rlen c)), cut c)]))).
      { cbn [xx turn_of tn_acts x_said play true_put negb orb does]. rewrite Ne, (proj2 (Nat.ltb_lt _ _) (Rl c)). reflexivity. }
      match type of Pl with _ = Some ?s => exists s end. constructor; [constructor| | | | | | | |]; cbn [x_sent x_took x_said x_got st_pipe st_log st_out]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard]; try assumption; try lia; try reflexivity.
      * rewrite length_app, repeat_length, A4. reflexivity.
      * intros k N. rewrite (set_other _ _ _ _ N). auto.
      * intros i k x y. rewrite in_app_iff, A8. cbn [In]. split; [intros [E|[E|[]]]; [exact E|discriminate E]|now left].
      * intros k j x. rewrite in_app_iff, A9. cbn [In]. split; [intros [E|[E|[]]]; [exact E|discriminate E]|now left].
      * intros j p Lj Lp. destruct (Nat.eq_dec j c) as [->|Nj].
        -- rewrite nth_error_app2 by lia. apply nth_error_repeat. lia.
        -- pose proof (upto_le rlen (S j) c ltac:(lia)) as U. cbn [upto] in U. rewrite nth_error_app1 by lia. apply A10; [lia|exact Lp].
      * unfold sent_ids in *. rewrite ?flat_map_app, A11. cbn. now rewrite ?app_nil_r.
      * apply (Ac_more _ _ xx _ A Pl); [|intros v []]. apply (tied_more _ _ _ _ A). intros k. cbn [st_log]. rewrite sent_at_app, read_at_app. exists [], []. cbn. rewrite !app_nil_r. repeat split; destruct k; reflexivity.
      * rewrite convs_app, C. reflexivity.
      * intros k N. rewrite wire_app, wire_one, (W k N). cbn. destruct k; [congruence|reflexivity].
    + pose proof (upto_le rlen (S d) c L) as Lr. cbn [upto] in Lr.
      assert (Pl : play true (St f [] l r) (tn_acts xx) = Some (St (set f 0 (Pipe (p_up (f 0)) (p_pos (f 0)) (p_eps (f 0)) (p_back (f 0)) (p_hpos (f 0) + rlen d) (p_heard (f 0) ++ [(p_hpos (f 0), p_hpos (f 0) + rlen d)]))) [] (l ++ [Read_ 0 (len (p_heard (f 0))) (p_hpos (f 0)) (p_hpos (f 0) + rlen d)]) r)).
      { cbn [xx turn_of tn_acts x_got play true_put negb orb does]. rewrite (proj2 (Nat.ltb_lt _ _) (Rl d)), (proj2 (Nat.leb_le _ _)) by lia. reflexivity. }
      match type of Pl with _ = Some ?s => exists s end. constructor; [constructor| | | | | | | |]; cbn [x_sent x_took x_said x_got st_pipe st_log st_out]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard]; try assumption; try lia; try reflexivity.
      * rewrite A5. reflexivity.
      * rewrite length_app, A6. cbn. lia.
      * intros k N. rewrite (set_other _ _ _ _ N). auto.
      * intros i k x y. rewrite in_app_iff, A8. cbn [In]. split; [intros [E|[E|[]]]; [exact E|discriminate E]|now left].
      * intros k j x. rewrite in_app_iff, A9. cbn [In]. split; [intros [E|[E|[]]]; [exact E|discriminate E]|now left].
      * unfold sent_ids in *. rewrite ?flat_map_app, A11. cbn. now rewrite ?app_nil_r.
      * apply (Ac_more _ _ xx _ A Pl); [|intros v []]. apply (tied_more _ _ _ _ A). intros k. cbn [st_log]. rewrite sent_at_app, read_at_app. eexists _, _. split; [reflexivity|]. split; [reflexivity|]. cbn [xx turn_of tn_wire x_got on_wire flat_map fst snd sent_at read_at app].
        rewrite (Nat.eqb_sym 0 k). destruct (k =? 0) eqn:K; [|split; reflexivity]. cbn. rewrite A5. split; reflexivity.
      * rewrite convs_app, C. reflexivity.
      * intros k N. rewrite wire_app, wire_one, (W k N). cbn. destruct k; [congruence|reflexivity].
Qed.
Corollary cut_real e h : Realizes e h -> Real h.
Proof. intros R. destruct (follow _ _ R) as (s & I). exists s. exact (in_real _ _ _ I). Qed.

(** ** The boundaries are right exactly if the lengths are (SD2-05) *)
Lemma same_upto n : (forall j, j < n -> cut j = size j) -> upto cut n = upto size n.
Proof. induction n as [|n IH]; intros H; [reflexivity|]. cbn. rewrite IH by auto. rewrite H by lia. reflexivity. Qed.
Theorem boundary_cut e h : Realizes e h -> (Boundary h <-> forall j, j < x_took e -> cut j = size j).
Proof.
  intros R. destruct (follow _ _ R) as (s & [[A1 A2 A3 A4 A5 A6 A7 A8 A9 _ _] A _ _ _ _ _ _ _]). pose proof (actual_account _ _ A) as Q. pose proof (account_run _ _ A) as Rn. pose proof (t_eps _ _ _ (told_run _ _ Rn)) as Ep. pose proof (t_pos _ _ _ (told_run _ _ Rn) 0) as Po.
  split.
  - intros (s1 & E & (B1 & B2 & B3)). rewrite Q in E. injection E as <-. intros j. induction j as [j IH] using lt_wf_ind. intros L.
    assert (Sm : upto cut j = upto size j) by (apply same_upto; intros k Lk; apply IH; lia).
    assert (N : nth_error (p_eps (st_pipe s 0)) j = Some (upto cut j, cut j)) by (rewrite A3; apply spans_nth; auto).
    destruct (B1 _ _ _ _ N) as (i & b & I). pose proof I as I'. apply A8 in I' as (_ & Li & Ea & ->). rewrite Sm in Ea.
    assert (j = i) as <-. { destruct (Nat.lt_trichotomy j i) as [K|[K|K]]; [pose proof (upto_lt size _ _ size_pos K)|exact K|pose proof (upto_lt size _ _ size_pos K)]; lia. }
    assert (C : In (Consumed 0 j (upto cut (S j))) (st_log s)) by (apply A9; auto). pose proof (size_pos j) as Sp.
    pose proof (B3 _ _ _ _ _ _ _ _ C N I ltac:(cbn; lia)) as X. cbn in X. lia.
  - intros H. exists s. split; [exact Q|]. pose proof (same_upto _ H) as Sm.
    assert (Ls : x_took e <= x_sent e). { destruct (Nat.le_gt_cases (x_took e) (x_sent e)) as [K|K]; [exact K|]. pose proof (upto_lt size _ _ size_pos K). lia. }
    assert (Nth : forall c j a m, nth_error (p_eps (st_pipe s c)) j = Some (a, m) -> c = 0 /\ j < x_took e /\ a = upto size j /\ m = size j).
    { intros c j a m N. destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (A7 _ D) in N; destruct j; discriminate N]. rewrite A3 in N. apply spans_nth in N as (Lj & -> & ->). split; [reflexivity|]. split; [exact Lj|]. split; [apply same_upto; intros; apply H; lia|now apply H]. }
    assert (One : forall i j, upto size i <= upto size j < upto size (S i) -> i = j).
    { intros i j K. destruct (Nat.lt_trichotomy i j) as [U|[U|U]]; [pose proof (upto_le size _ _ U)|exact U|pose proof (upto_lt size _ _ size_pos U)]; lia. }
    split; [|split].
    + intros c j a m N. apply Nth in N as (-> & Lj & -> & ->). exists j, (upto size (S j)). apply A8. repeat split; lia.
    + intros c j a m i a' b N I K. apply Nth in N as (-> & Lj & -> & ->). apply A8 in I as (_ & Li & -> & ->). apply One in K as <-. cbn. lia.
    + intros c j x a m i a' b C N I K. apply Nth in N as (-> & Lj & -> & ->). apply A8 in I as (_ & Li & -> & ->). apply One in K as <-. apply A9 in C as (_ & _ & ->). apply same_upto. intros; apply H; lia.
Qed.
(** Everything else is right as long as the client has read nothing, so
    the first wrong length is seen at once, before any answer. *)
Theorem cut_seen e h j : Realizes e h -> j < x_took e -> cut j <> size j -> ~ Sync2 h /\ ~ Core h.
Proof. intros R L N. assert (B : ~ Boundary h) by (intros B; exact (N (proj1 (boundary_cut _ _ R) B j L))). split; [intros [B' _ _ _ _ _ _]; exact (B B')|intros [B' _ _ _ _ _ _ _]; exact (B B')]. Qed.
(** With the right lengths every octet that comes back is of the request
    it is read for. *)
Lemma right_answers e h s : Inv e h s -> Wire e (wire 0 h) -> (forall j, j < x_took e -> cut j = size j) -> Answers s h.
Proof.
  intros [[A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11] A L1 L2 L3 O C W Cp] Wr H c k y p B N Lp Eb. destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (W _ D) in N; destruct k; discriminate N].
  assert (Lk : k < x_got e) by (rewrite <- (length_seq (x_got e) 0), <- (length_map reading), <- (wr_reads _ _ Wr); apply nth_error_Some; now rewrite N).
  rewrite (wr_reads _ _ Wr), nth_error_map, (nth_error_nth' _ 0) in N by (now rewrite length_seq). rewrite seq_nth in N by exact Lk. cbn [option_map Nat.add] in N. injection N as <-. cbn [reading rd_from rd_to rd_owner] in *.
  rewrite (A10 k p ltac:(lia) Lp) in Eb. injection Eb as <-. pose proof (Cut k) as Ck. assert (Sm : upto cut k = upto size k) by (apply same_upto; intros; apply H; lia). pose proof (H k ltac:(lia)) as Hk.
  assert (Lu : upto cut k + cut k <= len (p_up (st_pipe s 0))). { rewrite A1. pose proof (t_pos _ _ _ (told_run _ _ (account_run _ _ A)) 0) as Q. rewrite A2, A1 in Q. pose proof (upto_le cut (S k) (x_took e) ltac:(lia)) as M. cbn in M. lia. }
  split.
  - intros Z. apply (f_equal (@len _)) in Z. rewrite slice_len in Z by exact Lu. cbn in Z. lia.
  - intros q i Iq Ei. rewrite A11, (nth_error_nth' _ 0) in Ei by (rewrite length_seq; lia). rewrite seq_nth in Ei by lia. injection Ei as <-. cbn.
    apply In_nth_error in Iq as (n & En). assert (Ln : n < cut k) by (rewrite <- (slice_len (upto cut k) (cut k) _ Lu); apply nth_error_Some; now rewrite En).
    unfold slice in En. rewrite nth_error_firstn, nth_error_skipn in En. rewrite (proj2 (Nat.ltb_lt _ _) Ln) in En.
    assert (I : In (Sent k 0 (upto size k) (upto size (S k))) (st_log s)) by (apply A8; repeat split; lia). pose proof (t_up _ _ _ (told_run _ _ (account_run _ _ A)) _ _ _ _ (upto cut k + n) I ltac:(cbn; lia)) as U. congruence.
Qed.
(** The core accepts exactly the executions in which the origin took
    every request at its true length (SD2-05). *)
Theorem core_cut e h : Realizes e h -> (Core h <-> forall j, j < x_took e -> cut j = size j).
Proof.
  intros R. split; [intros C; exact (proj1 (boundary_cut _ _ R) (co_boundary _ C))|]. intros H. destruct (follow _ _ R) as (s & I). pose proof (wire_of _ _ R) as Wr. pose proof (right_answers _ _ _ I Wr H) as An. destruct I as [_ A _ _ _ O C W Cp]. pose proof (actual_account _ _ A) as Q.
  constructor.
  - exact (proj2 (boundary_cut _ _ R) H).
  - exists s. split; [exact Q|]. intros i B I. rewrite O in I. destruct I.
  - exists s. split; [exact Q|]. intros v I. rewrite C in I. destruct I.
  - intros (e1 & e2 & e3 & i & c & x & n & x' & n' & E & _). apply (Cp i c x n). rewrite E. apply in_elt.
  - intros v I. apply committed_in in I. rewrite C in I. destruct I.
  - intros c (t1 & x & t2 & i & m & E & T & N). destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (W _ D) in E; destruct t1; discriminate E]. assert (Ix : In x (wire 0 h)) by (rewrite E; apply in_elt). apply N. rewrite (wr_level _ _ Wr _ Ix _ _ T). split; [discriminate|].
    intros (gs & J). destruct (wr_none _ _ Wr (XsSwitch i gs) ltac:(rewrite E; apply in_or_app; now left) i gs eq_refl).
  - exists s. auto.
  - intros c. destruct (Nat.eq_dec c 0) as [->|D]; [exact (wr_ends _ _ Wr)|]. rewrite (W _ D). intros (t1 & x & t2 & i & a & z & fin & E & _). destruct t1; discriminate E.
Qed.
(** Every wrong length is met by some execution. *)
Lemma can_write a : exists h, Realizes (Ex a 0 0 0) h.
Proof. induction a as [|a (h & R)]; [exists []; constructor|]. eexists. exact (Re_more _ _ _ _ R (S_write a 0 0 0)). Qed.
Lemma can_take a b : upto cut b <= upto size a -> exists h, Realizes (Ex a b 0 0) h.
Proof. induction b as [|b IH]; intros L; [apply can_write|]. destruct (IH ltac:(cbn in L; lia)) as (h & R). eexists. exact (Re_more _ _ _ _ R (S_take a b 0 0 L)). Qed.
Lemma enough n : n <= upto size n.
Proof. induction n as [|n IH]; [lia|]. cbn. pose proof (size_pos n). lia. Qed.
Theorem cut_reached j : cut j <> size j -> exists e h, Realizes e h /\ ~ Core h /\ ~ Sync2 h.
Proof.
  intros N. destruct (can_take (upto cut (S j)) (S j) (enough _)) as (h & R). eexists _, h. split; [exact R|]. destruct (cut_seen _ _ j R ltac:(cbn; lia) N). auto.
Qed.
Theorem system_right : (forall e h, Realizes e h -> Core h) <-> forall j, cut j = size j.
Proof.
  split; [|intros H e h R; apply (core_cut _ _ R); auto]. intros H j. destruct (Nat.eq_dec (cut j) (size j)) as [E|N]; [exact E|]. destruct (cut_reached j N) as (e & h & R & C & _). destruct (C (H _ _ R)).
Qed.
End System.
