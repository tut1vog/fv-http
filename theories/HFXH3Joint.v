(** * HF-X-VII, HFX64 to HFX68 (file HFXH3Joint): the count window from
      the two ends' own conformance
    [HFXH3Plays.fields_agree] took the count window [CountWindow] as a
    premise.  Here it is derived.  One direction of QPACK is looked at as a
    whole: the writer's part [Out] (its encoder), the reader's part [In_]
    (its decoder), the feedback the reader has written and the writer has
    yet to read, the feedback the reader owes and has yet to write, and the
    field sections the writer has written and the reader has yet to read.
    - [JInv]: what holds of all that at every moment.  Once the writer has
      heard all the reader has said and owes, the encoder's count of
      acknowledged insertions is the decoder's count of reported ones, and
      what is outstanding on a stream is what the reader has yet to finish
      there (RFC 9204 §§2.1.1, 2.1.4, 4.4);
    - [window_now]: from it, a section the reader is to read next on a
      stream it has not abandoned is in the window, because the encoder
      evicts only what is acknowledged and not referenced by what is
      outstanding;
    - [count_window]: hence [CountWindow], for every conforming writer and
      reader with the same largest capacity, whose other direction is
      played by the same two ends (so that the reader's feedback reaches
      the writer as written), and whose reader does not read a field block
      on a stream after abandoning it ([Final]).
    [Final] is the reader's own obligation: a stream it has cancelled
    stays cancelled (RFC 9204 §2.2.2.2).  [HFXH3JointEx] shows what happens
    without it. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Need HFXH3Life.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The encoder, after it has heard the feedback under way *)
Fixpoint replies e (fb : list feedback) : option encoder := match fb with [] => Some e | f :: r => match respond e f with Some e' => replies e' r | None => None end end.
Lemma replies_app e a b : replies e (a ++ b) = match replies e a with Some e' => replies e' b | None => None end.
Proof. revert e. induction a as [|f a IH]; intros e; [reflexivity|]. cbn [app replies]. now destruct (respond e f). Qed.
Lemma replies_least fb : forall e e', replies e fb = Some e' -> known e <= known e' /\ incl (outstanding e') (outstanding e) /\ dynamic e' = dynamic e.
Proof.
  induction fb as [|f fb IH]; intros e e'; cbn [replies]; [intros [= <-]; repeat split; auto; apply incl_refl|]. destruct (respond e f) as [e1|] eqn:R; [|discriminate]. intros H.
  destruct (IH _ _ H) as (A & B & C), (feedback_progress _ _ _ R) as (A' & B' & C' & D'). split; [lia|]. split; [eapply incl_tran; eauto|]. congruence.
Qed.
Definition push e s := Encoder (dynamic e) (known e) (outstanding e ++ [s]) (budget e).
Lemma take_snoc id l s h r : take_first id l = Some (h,r) -> take_first id (l ++ [s]) = Some (h,r ++ [s]).
Proof.
  revert h r. induction l as [|x l IH]; intros h r; cbn [app take_first]; [discriminate|]. destruct (stream x =? id); [now intros [= <- <-]|].
  destruct (take_first id l) as [[a b]|]; [|discriminate]. rewrite (IH _ _ eq_refl). cbn. now intros [= <- <-].
Qed.
Definition cancels id (fb : list feedback) := existsb (fun f => match f with Cancel i => i =? id | _ => false end) fb.
Lemma replies_push fb s : forall e e', replies e fb = Some e' -> replies (push e s) fb = Some (if cancels (stream s) fb then e' else push e' s).
Proof.
  induction fb as [|f fb IH]; intros e e'; cbn [replies cancels existsb]; [now intros [= <-]|]. destruct (respond e f) as [e1|] eqn:R; [|discriminate]. intros H.
  destruct f as [i|i|n]; cbn [respond push dynamic known outstanding budget] in *.
  - destruct (take_first i (outstanding e)) as [[h r]|] eqn:T; [|discriminate]. rewrite (take_snoc _ _ _ _ _ T). injection R as <-. exact (IH _ _ H).
  - injection R as <-. unfold remove_stream in *. rewrite filter_app. cbn [filter]. rewrite (Nat.eqb_sym i). destruct (stream s =? i) eqn:Q; cbn [negb orb].
    + rewrite app_nil_r. exact H.
    + exact (IH _ _ H).
  - destruct (_ && _); [|discriminate]. injection R as <-. exact (IH _ _ H).
Qed.
Definition with_table e t := Encoder t (known e) (outstanding e) (budget e).
Lemma replies_table fb t : forall e e', replies e fb = Some e' -> inserted (dynamic e) <= inserted t -> replies (with_table e t) fb = Some (with_table e' t).
Proof.
  induction fb as [|f fb IH]; intros e e'; cbn [replies]; [now intros [= <-]|]. destruct (respond e f) as [e1|] eqn:R; [|discriminate]. intros H L.
  destruct f as [i|i|n]; cbn [respond with_table dynamic known outstanding budget] in *.
  - destruct (take_first i (outstanding e)) as [[h r]|]; [|discriminate]. injection R as <-. exact (IH _ _ H L).
  - injection R as <-. exact (IH _ _ H L).
  - destruct (_ && _) eqn:G; [|discriminate]. injection R as <-. apply andb_true_iff in G as [G1 G2]. apply Nat.leb_le in G2. rewrite G1, (proj2 (Nat.leb_le _ _)) by lia. exact (IH _ _ H L).
Qed.

(** ** Per stream *)
Definition mine id (l : list section) := filter (fun s => stream s =? id) l.
Definition nonzero (l : list section) := filter (fun s => negb (ric s =? 0)) l.
Lemma take_first_mine id l h r : take_first id l = Some (h, r) -> mine id l = h :: mine id r /\ forall j, j <> id -> mine j r = mine j l.
Proof.
  intros T. destruct (first_spec _ _ _ _ T) as (a & c & -> & -> & S & F). unfold mine. rewrite !filter_app. cbn [filter]. rewrite S, Nat.eqb_refl.
  assert (Z : filter (fun s => stream s =? id) a = []).
  { clear T. induction F as [|x a P F IH]; [reflexivity|]. cbn. apply Nat.eqb_neq in P. rewrite P. exact IH. }
  rewrite Z. split; [reflexivity|]. intros j N. rewrite !filter_app. cbn [filter]. rewrite S. replace (id =? j) with false by (symmetry; apply Nat.eqb_neq; auto). reflexivity.
Qed.
Lemma mine_remove id j l : j <> id -> mine j (remove_stream id l) = mine j l.
Proof.
  intros N. unfold mine, remove_stream. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (stream x =? id) eqn:A; destruct (stream x =? j) eqn:B; cbn; rewrite ?IH, ?A, ?B; auto.
  apply Nat.eqb_eq in A, B. congruence.
Qed.
Lemma mine_app id a c : mine id (a ++ c) = mine id a ++ mine id c.
Proof. apply filter_app. Qed.
Lemma nonzero_app a c : nonzero (a ++ c) = nonzero a ++ nonzero c.
Proof. apply filter_app. Qed.

Lemma mine_take id l h z : mine id l = h :: z -> exists rest, take_first id l = Some (h, rest).
Proof.
  induction l as [|x l IH]; intros M; [discriminate|]. unfold mine in M. cbn in M. cbn [take_first].
  destruct (stream x =? id); [injection M as -> _; eauto|]. destruct (IH M) as [rest R]. rewrite R. cbn. eauto.
Qed.
Lemma map_remove id (l : list (section * nat)) : map fst (filter (fun x => negb (stream (fst x) =? id)) l) = remove_stream id (map fst l).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (stream (fst x) =? id); cbn; rewrite IH; reflexivity. Qed.
Lemma mine_remove_same id l : mine id (remove_stream id l) = [].
Proof. induction l as [|x l IH]; [reflexivity|]. unfold mine, remove_stream in *. cbn. destruct (stream x =? id) eqn:S; cbn; [exact IH|]. rewrite S. exact IH. Qed.

(** ** Decoders and their pending sections *)
Lemma deliver_inv d s fs f d' : decoder_step d (Deliver s fs f) d' -> exists rest0, take_first (stream s) (pending d) = Some (s, rest0) /\
  f = acknowledge s /\ d' = Decoder (resident_table d) (Nat.max (reported d) (ric s)) rest0 (allowance d).
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma abandon_inv d id f d' : decoder_step d (Abandon id f) d' -> emit_cancel d id f /\ d' = Decoder (resident_table d) (reported d) (remove_stream id (pending d)) (allowance d).
Proof. intros H. inversion H; subst. auto. Qed.
Lemma notify_inv d n d' : decoder_step d (Notify n) d' -> 0 < n /\ reported d + n <= actual d /\ d' = Decoder (resident_table d) (reported d + n) (pending d) (allowance d).
Proof. intros H. inversion H; subst. auto. Qed.
Lemma take_src_first id l x rest : take_src id l = Some (x, rest) -> take_first id (map fst l) = Some (fst x, map fst rest).
Proof.
  revert x rest. induction l as [|z l IH]; intros x rest; cbn; [discriminate|]. destruct (stream (fst z) =? id); [now intros [= <- <-]|].
  destruct (take_src id l) as [[x' r']|]; [|discriminate]. cbn. intros [= <- <-]. rewrite (IH _ _ eq_refl). reflexivity.
Qed.

(** ** Instructions *)
Lemma built_build m cs t : Built (start m) cs t -> build (start m) cs = Some t.
Proof.
  intros B. induction B as [|cs t c t' B IH A]; [reflexivity|].
  revert IH. generalize (start m) as t0. clear B. induction cs as [|c0 cs IHc]; intros t0 H; cbn in H |- *.
  - injection H as ->. rewrite A. reflexivity.
  - destruct (apply_instruction t0 c0); [|discriminate]. exact (IHc _ H).
Qed.
Lemma count_prefix a z : count_ins a <= count_ins (a ++ z).
Proof. unfold count_ins. rewrite filter_app, length_app. lia. Qed.
Lemma used_many l : 32 * length l <= used l.
Proof. induction l as [|f l IH]; [cbn; lia|]. cbn [length used]. unfold cost. lia. Qed.
Lemma entries_few t : fits t -> length (entries t) <= maximum t / 32.
Proof. intros [A B]. pose proof (used_many (entries t)). apply Nat.div_le_lower_bound; lia. Qed.
Lemma minimum_met l : 0 < minimum l -> exists i, In i l /\ minimum l = S i.
Proof.
  induction l as [|x l IH]; cbn [minimum fold_right]; [lia|]. fold (minimum l). intros L. destruct (Nat.le_gt_cases (minimum l) (S x)) as [C|C]; [exists x; split; [now left|lia]|].
  destruct IH as (i & I & E); [lia|]. exists i. split; [now right|lia].
Qed.
Lemma evictions_kept e c e' : update e c e' -> dropped (dynamic e) <= known e -> dropped (dynamic e') <= known e'.
Proof.
  intros [_ [t' [_ [L ->]]]] K. cbn [dynamic known]. destruct (Nat.le_gt_cases (dropped t') (dropped (dynamic e))) as [C|C]; [lia|].
  destruct (L (dropped t' - 1) ltac:(lia) ltac:(lia)) as [E _]. lia.
Qed.

(** ** One step of each part *)
Section Steps.
Variables (p q : limits) (m b : nat) (w : side).
Inductive OStep (o : outst) : xev -> outst -> Prop :=
| OS_type sid txt ty : read_unit p (o_own o sid) txt = Some (UType ty, []) -> (is_enc ty = true -> o_elane o = None) ->
    OStep o (XSay w sid txt (UType ty) None) (Outst (o_enc o) (set_kind (o_own o) sid (UType ty)) (if is_enc ty then Some sid else o_elane o) (o_peer o) (o_dlane o))
| OS_ins sid txt c e' : o_elane o = Some sid -> read_unit p (o_own o sid) txt = Some (UIns c, []) -> update (o_enc o) c e' ->
    OStep o (XSay w sid txt (UIns c) None) (Outst e' (o_own o) (o_elane o) (o_peer o) (o_dlane o))
| OS_head sid txt blk s fs e' : o_own o sid = Typed Requested -> read_unit p (o_own o sid) txt = Some (UFrame (FHeaders blk), []) ->
    parse_section p (dynamic (o_enc o)) sid blk = Some s -> emit (o_enc o) s fs e' ->
    OStep o (XSay w sid txt (UFrame (FHeaders blk)) (Some fs)) (Outst e' (o_own o) (o_elane o) (o_peer o) (o_dlane o))
| OS_frame sid txt f : not_headers f = true -> read_unit p (o_own o sid) txt = Some (UFrame f, []) -> OStep o (XSay w sid txt (UFrame f) None) o
| OS_feed sid txt f : read_unit p (o_own o sid) txt = Some (UFeed f, []) -> OStep o (XSay w sid txt (UFeed f) None) o
| OS_rtype sid txt ty : read_unit q (o_peer o sid) txt = Some (UType ty, []) -> (is_dec ty = true -> o_dlane o = None) ->
    OStep o (XRead w sid txt (UType ty)) (Outst (o_enc o) (o_own o) (o_elane o) (set_kind (o_peer o) sid (UType ty)) (if is_dec ty then Some sid else o_dlane o))
| OS_rfeed sid txt f e' : o_dlane o = Some sid -> read_unit q (o_peer o sid) txt = Some (UFeed f, []) -> respond (o_enc o) f = Some e' ->
    OStep o (XRead w sid txt (UFeed f)) (Outst e' (o_own o) (o_elane o) (o_peer o) (o_dlane o))
| OS_rother sid txt u : no_type u = true -> no_feed u = true -> OStep o (XRead w sid txt u) o
| OS_dec op j : OStep o (XDec w op j) o
| OS_else e : quiet w e = true -> OStep o e o.
Lemma out_snoc t e o' : Out p q m b w (t ++ [e]) o' -> exists o, Out p q m b w t o /\ OStep o e o'.
Proof.
  intros H. remember (t ++ [e]) as tt eqn:Et. destruct H; try (destruct t; discriminate); apply app_inj_tail in Et as [<- <-];
    eexists; (split; [eassumption|]); econstructor; eassumption.
Qed.

Inductive IStep (t : list xev) (i : inst) : xev -> inst -> Prop :=
| IS_rtype sid txt ty : read_unit p (i_peer i sid) txt = Some (UType ty, []) -> (is_enc ty = true -> i_elane i = None) ->
    IStep t i (XRead w sid txt (UType ty))
      (Inst (i_dec i) (set_kind (i_peer i) sid (UType ty)) (if is_enc ty then Some sid else i_elane i) (i_own i) (i_dlane i) (i_owe i) (i_src i))
| IS_rins sid txt c d' : i_elane i = Some sid -> read_unit p (i_peer i sid) txt = Some (UIns c, []) -> decoder_step (i_dec i) (Instruction c) d' ->
    IStep t i (XRead w sid txt (UIns c)) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i) (i_src i))
| IS_rhead sid txt blk s d' : i_peer i sid = Typed Requested -> read_unit p (i_peer i sid) txt = Some (UFrame (FHeaders blk), []) ->
    parse_section p (resident_table (i_dec i)) sid blk = Some s -> decoder_step (i_dec i) (Begin s) d' ->
    IStep t i (XRead w sid txt (UFrame (FHeaders blk))) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i) (i_src i ++ [(s, length (heard w sid t))]))
| IS_rframe sid txt f : not_headers f = true -> read_unit p (i_peer i sid) txt = Some (UFrame f, []) -> IStep t i (XRead w sid txt (UFrame f)) i
| IS_rfeed sid txt f : read_unit p (i_peer i sid) txt = Some (UFeed f, []) -> IStep t i (XRead w sid txt (UFeed f)) i
| IS_deliver s fs f j rest d' : take_src (stream s) (i_src i) = Some ((s, j), rest) -> decoder_step (i_dec i) (Deliver s fs f) d' ->
    IStep t i (XDec w (Deliver s fs f) j) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i ++ owed f) rest)
| IS_abandon id f j d' : decoder_step (i_dec i) (Abandon id f) d' ->
    IStep t i (XDec w (Abandon id f) j) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i ++ owed f) (filter (fun x => negb (stream (fst x) =? id)) (i_src i)))
| IS_notify n j d' : decoder_step (i_dec i) (Notify n) d' ->
    IStep t i (XDec w (Notify n) j) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i ++ [Increment n]) (i_src i))
| IS_stype sid txt ty : read_unit q (i_own i sid) txt = Some (UType ty, []) -> (is_dec ty = true -> i_dlane i = None) ->
    IStep t i (XSay w sid txt (UType ty) None)
      (Inst (i_dec i) (i_peer i) (i_elane i) (set_kind (i_own i) sid (UType ty)) (if is_dec ty then Some sid else i_dlane i) (i_owe i) (i_src i))
| IS_sfeed sid txt f owe : i_dlane i = Some sid -> read_unit q (i_own i sid) txt = Some (UFeed f, []) -> i_owe i = f :: owe ->
    IStep t i (XSay w sid txt (UFeed f) None) (Inst (i_dec i) (i_peer i) (i_elane i) (i_own i) (i_dlane i) owe (i_src i))
| IS_sother sid txt u fs : no_type u = true -> no_feed u = true -> IStep t i (XSay w sid txt u fs) i
| IS_else e : quiet w e = true -> IStep t i e i.
Lemma in_snoc t e i' : In_ p q m b w (t ++ [e]) i' -> exists i, In_ p q m b w t i /\ IStep t i e i'.
Proof.
  intros H. remember (t ++ [e]) as tt eqn:Et. destruct H; try (destruct t; discriminate); apply app_inj_tail in Et as [<- <-];
    eexists; (split; [eassumption|]); econstructor; eassumption.
Qed.
End Steps.

(** ** What a trace says *)
Definition feed_of (l : list (bytes * unit3)) : list feedback := flat_map (fun x => match snd x with UFeed f => [f] | _ => [] end) l.
Definition starts_dec (l : list (bytes * unit3)) : Prop := exists txt ty rest, l = (txt, UType ty) :: rest /\ is_dec ty = true.
Definition dl_feed (d : option nat) (g : nat -> list (bytes * unit3)) : list feedback := match d with Some sid => feed_of (g sid) | None => [] end.
Definition is_hd (x : bytes * unit3) : bool := match snd x with UFrame (FHeaders _) => true | _ => false end.
Definition hcountL (l : list (bytes * unit3)) : nat := length (filter is_hd l).
Definition abandoned (r : side) (id : nat) (t : list xev) : Prop := exists f j, List.In (XDec r (Abandon id f) j) t.
(** The reader reads no field block on a stream it has abandoned. *)
Definition Final (r : side) (t : list xev) : Prop :=
  forall t1 t2 id f j txt blk, t = t1 ++ XDec r (Abandon id f) j :: t2 -> ~ List.In (XRead r id txt (UFrame (FHeaders blk))) t2.

Lemma classic_headers w id e : (exists txt blk fs, e = XSay w id txt (UFrame (FHeaders blk)) fs) \/ (forall txt blk fs, e <> XSay w id txt (UFrame (FHeaders blk)) fs).
Proof.
  destruct e as [v sid txt u fs| | | | | | | |]; try (right; intros; discriminate). destruct u as [|[]| |]; try (right; intros ? ? ? Hc; discriminate Hc).
  destruct (same_side v w && (sid =? id)) eqn:S.
  - apply andb_true_iff in S as [S1 S2]. apply same_side_iff in S1 as ->. apply Nat.eqb_eq in S2 as ->. left. eauto.
  - right. intros txt' blk fs' Hc. injection Hc as -> -> _ _ _. rewrite same_side_refl, Nat.eqb_refl in S. discriminate.
Qed.
Lemma feed_of_app a c : feed_of (a ++ c) = feed_of a ++ feed_of c.
Proof. apply flat_map_app. Qed.
Lemma hcountL_app a c : hcountL (a ++ c) = hcountL a + hcountL c.
Proof. unfold hcountL. rewrite filter_app, length_app. reflexivity. Qed.

(** The sections of the HEADERS frames [w] writes on a stream, as its
    own table read them when it wrote them. *)
Section Written.
Variables (p : limits) (m : nat) (w : side).
Definition sec_of (id : nat) (cs : list instruction) (e : xev) : list section :=
  match e with
  | XSay v sid _ (UFrame (FHeaders blk)) _ =>
      if same_side v w && (sid =? id) then
        match build (start m) cs with Some tb => match parse_section p tb id blk with Some s => [s] | None => [] end | None => [] end
      else []
  | _ => [] end.
Fixpoint secs_go (id : nat) (cs : list instruction) (t : list xev) : list section :=
  match t with [] => [] | e :: t' => sec_of id cs e ++ secs_go id (cs ++ said_ins w [e]) t' end.
Definition wsecs (id : nat) (t : list xev) : list section := secs_go id [] t.
Lemma secs_go_snoc id t e : forall cs, secs_go id cs (t ++ [e]) = secs_go id cs t ++ sec_of id (cs ++ said_ins w t) e.
Proof.
  induction t as [|e0 t IH]; intros cs; cbn [app secs_go].
  - rewrite !app_nil_r. reflexivity.
  - rewrite IH, app_assoc. change (e0 :: t) with ([e0] ++ t). rewrite said_ins_app, app_assoc. reflexivity.
Qed.
Lemma wsecs_snoc id t e : wsecs id (t ++ [e]) = wsecs id t ++ sec_of id (said_ins w t) e.
Proof. unfold wsecs. rewrite secs_go_snoc. reflexivity. Qed.

Lemma wsecs_entry id t k s : nth_error (wsecs id t) k = Some s ->
  exists u1 u2 txt blk fs tb, t = u1 ++ XSay w id txt (UFrame (FHeaders blk)) fs :: u2 /\ length (wsecs id u1) = k /\
    Built (start m) (said_ins w u1) tb /\ parse_section p tb id blk = Some s.
Proof.
  revert k. induction t as [|e t IH] using rev_ind; intros k H; [destruct k; discriminate|].
  rewrite wsecs_snoc in H. destruct (Nat.lt_ge_cases k (length (wsecs id t))) as [L|L].
  - rewrite nth_error_app1 in H by exact L. destruct (IH _ H) as (u1 & u2 & txt & blk & fs & tb & E & R). exists u1, (u2 ++ [e]), txt, blk, fs, tb.
    split; [rewrite E, <- app_assoc; reflexivity|exact R].
  - rewrite nth_error_app2 in H by exact L. unfold sec_of in H.
    destruct e as [v sid txt u fs| | | | | | | |]; try (cbv iota beta in H; rewrite nth_error_nil in H; discriminate H).
    destruct u as [|[]| |]; try (cbv iota beta in H; rewrite nth_error_nil in H; discriminate H).
    destruct (same_side v w && (sid =? id)) eqn:S; [|cbv iota beta in H; rewrite nth_error_nil in H; discriminate H].
    destruct (build (start m) (said_ins w t)) as [tb|] eqn:B; [|cbv iota beta in H; rewrite nth_error_nil in H; discriminate H].
    destruct (parse_section p tb id block) as [s0|] eqn:P; [|cbv iota beta in H; rewrite nth_error_nil in H; discriminate H].
    destruct (k - length (wsecs id t)) eqn:K; [cbn in H|cbn in H; rewrite nth_error_nil in H; discriminate H]. injection H as ->.
    apply andb_true_iff in S as [S1 S2]. apply same_side_iff in S1 as ->. apply Nat.eqb_eq in S2 as ->.
    exists t, [], txt, block, fs, tb. split; [reflexivity|]. split; [lia|]. split; [exact (built_of _ _ _ B)|exact P].
Qed.
End Written.

Lemma say_pos_unique w id t : forall u1 x1 a1 f1 u2 u1' x1' a1' f1' u2', t = u1 ++ XSay w id x1 a1 f1 :: u2 -> t = u1' ++ XSay w id x1' a1' f1' :: u2' ->
  length (said w id u1) = length (said w id u1') -> u1 = u1'.
Proof.
  induction t as [|e t IH]; intros u1 x1 a1 f1 u2 u1' x1' a1' f1' u2' E E' L; [destruct u1; discriminate|].
  destruct u1 as [|y u1]; destruct u1' as [|y' u1'].
  - reflexivity.
  - exfalso. cbn in E. injection E as Ee _. subst e. injection E' as Ey _. subst y'. cbn in L. rewrite same_side_refl, Nat.eqb_refl in L. cbn in L. discriminate.
  - exfalso. cbn in E'. injection E' as Ee _. subst e. injection E as Ey _. subst y. cbn in L. rewrite same_side_refl, Nat.eqb_refl in L. cbn in L. discriminate.
  - injection E as <- E. injection E' as <- E'. f_equal. apply (IH _ _ _ _ _ _ _ _ _ _ E E').
    change (e :: u1) with ([e] ++ u1) in L. change (e :: u1') with ([e] ++ u1') in L. rewrite !said_app, !length_app in L. lia.
Qed.
Lemma hd_pos_unique (l : list (bytes * unit3)) : forall a x c a' x' c', l = a ++ x :: c -> l = a' ++ x' :: c' -> is_hd x = true -> is_hd x' = true ->
  hcountL a = hcountL a' -> a = a'.
Proof.
  induction l as [|y l IH]; intros a x c a' x' c' E E' H H' L; [destruct a; discriminate|].
  destruct a as [|z a]; destruct a' as [|z' a'].
  - reflexivity.
  - exfalso. injection E as Ee _. subst y. injection E' as Ey _. subst z'. unfold hcountL in L. cbn in L. rewrite H in L. discriminate.
  - exfalso. injection E' as Ee _. subst y. injection E as Ey _. subst z. unfold hcountL in L. cbn in L. rewrite H' in L. discriminate.
  - injection E as <- E. injection E' as <- E'. f_equal. apply (IH _ _ _ _ _ _ E E' H H').
    unfold hcountL in L |- *. cbn in L. destruct (is_hd y); cbn in L; lia.
Qed.

(** ** The instructions read are the first ones written *)
Lemma ins_prefix t st w p1 q1 m1 b1 o p2 q2 m2 b2 i : XRun t st -> Out p1 q1 m1 b1 w t o -> In_ p2 q2 m2 b2 (opposite w) t i ->
  exists z, said_ins w t = heard_ins (opposite w) t ++ z.
Proof.
  intros R O I. destruct (in_inv _ _ _ _ _ _ _ I) as [_ LI SI _]. destruct (out_inv _ _ _ _ _ _ _ O) as [_ LO _ YO].
  rewrite LI, LO. destruct (i_elane i) as [sid'|] eqn:Ei; [|exists (said_ins w t); rewrite LO; reflexivity].
  assert (Os : o_elane o = Some sid').
  { apply YO. destruct (SI _ eq_refl) as [x [ty [rs [Hx En]]]]. pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid') as U'.
    rewrite Hx in U'. destruct (said w sid' t) as [|y ys]; [discriminate|]. cbn in U'. injection U' as <- _. exists x, ty, ys. auto. }
  rewrite Os. cbn. rewrite (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid'). destruct (ins_firstn (length (heard (opposite w) sid' t)) (said w sid' t)) as [z Z].
  exists z. exact Z.
Qed.

Lemma skipn_nth {A : Type} (l : list A) k x : nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
Proof. revert k. induction l as [|y l IH]; intros k H; [destruct k; discriminate|]. destruct k as [|k]; cbn in H |- *; [injection H as ->; reflexivity|exact (IH _ H)]. Qed.

Lemma feed_firstn n l : exists z, feed_of l = feed_of (firstn n l) ++ z.
Proof. exists (feed_of (skipn n l)). rewrite <- feed_of_app, firstn_skipn. reflexivity. Qed.
Lemma starts_dec_app l x : starts_dec l -> starts_dec (l ++ x).
Proof. intros (txt & ty & rest & -> & D). exists txt, ty, (rest ++ x). auto. Qed.
Lemma starts_dec_snoc l x u : starts_dec (l ++ [(x, u)]) -> no_type u = true -> starts_dec l.
Proof.
  intros (txt & ty & rest & E & S) N. destruct l as [|y l].
  - cbn in E. injection E as _ -> _. cbn in N. discriminate N.
  - injection E as -> _. exists txt, ty, l. auto.
Qed.
Lemma starts_dec_firstn l n : starts_dec (firstn n l) -> starts_dec l.
Proof. intros (txt & ty & rest & E & D). destruct n; [discriminate|]. destruct l as [|y l]; [discriminate|]. cbn in E. injection E as -> _. exists txt, ty, l. auto. Qed.
Lemma units_app pp k a c : Units pp k (a ++ c) -> Units pp k a /\ Units pp (kind_after k a) c.
Proof.
  revert k. induction a as [|[x u] a IH]; intros k H; [split; [constructor|exact H]|]. inversion H as [|k0 x0 u0 l0 R U]; subst.
  destruct (IH _ U) as [A C]. split; [constructor; assumption|exact C].
Qed.
Lemma type_first pp sid l txt ty : Units pp (kind0 sid) (l ++ [(txt, UType ty)]) -> l = [].
Proof.
  intros U. destruct (units_app _ _ _ _ U) as [A C]. inversion C as [|k0 x0 u0 l0 R _]; subst. exact (first_type _ _ _ _ _ _ A R).
Qed.
Lemma ss_opp w : same_side w (opposite w) = false /\ same_side (opposite w) w = false.
Proof. destruct w; split; reflexivity. Qed.
Lemma abandoned_snoc x id t e : abandoned x id (t ++ [e]) <-> abandoned x id t \/ exists f j, e = XDec x (Abandon id f) j.
Proof.
  unfold abandoned. split.
  - intros (f & j & H). apply in_app_or in H as [H|[H|[]]]; [left; eauto|right; eauto].
  - intros [(f & j & H)|(f & j & ->)]; exists f, j; apply in_or_app; [left; exact H|right; left; reflexivity].
Qed.
Lemma sec_of_nil p m w id cs e : (forall txt blk fs, e <> XSay w id txt (UFrame (FHeaders blk)) fs) -> sec_of p m w id cs e = [].
Proof.
  intros N. destruct e as [v sid txt u fs| | | | | | | |]; try reflexivity. cbn. destruct u as [|[]| |]; try reflexivity.
  destruct (same_side v w && (sid =? id)) eqn:S; [|reflexivity]. exfalso. apply andb_true_iff in S as [S1 S2].
  apply same_side_iff in S1 as ->. apply Nat.eqb_eq in S2 as ->. eapply N. reflexivity.
Qed.
Lemma hd_said_nil w id e : (forall txt blk fs, e <> XSay w id txt (UFrame (FHeaders blk)) fs) -> hcountL (said w id [e]) = 0.
Proof.
  intros N. destruct e as [v sid txt u fs| | | | | | | |]; try reflexivity. rewrite said_one. destruct (same_side v w && (sid =? id)) eqn:S; [|reflexivity].
  apply andb_true_iff in S as [S1 S2]. apply same_side_iff in S1 as ->. apply Nat.eqb_eq in S2 as ->.
  destruct u as [|[]| |]; try reflexivity. exfalso. eapply N. reflexivity.
Qed.
Lemma wsecs_count p q m b w t o : Out p q m b w t o -> forall id, length (wsecs p m w id t) = hcountL (said w id t).
Proof.
  revert o. induction t as [|e t IH] using rev_ind; intros o' H id; [reflexivity|]. destruct (out_snoc _ _ _ _ _ _ _ _ H) as [o [O S]].
  rewrite wsecs_snoc, length_app, said_app, hcountL_app, (IH _ O).
  destruct (classic_headers w id e) as [(txt & blk & fs & ->)|N].
  - inversion S; subst.
    + destruct (out_inv _ _ _ _ _ _ _ O) as [Bo _ _ _]. cbn. rewrite same_side_refl, Nat.eqb_refl, (built_build _ _ _ Bo). match goal with P : parse_section _ _ _ _ = _ |- _ => rewrite P end.
      cbn. rewrite ?same_side_refl, ?Nat.eqb_refl. reflexivity.
    + match goal with Nh : not_headers _ = true |- _ => discriminate Nh end.
    + match goal with Q : quiet _ _ = true |- _ => cbn in Q; rewrite same_side_refl in Q; discriminate Q end.
  - rewrite sec_of_nil, hd_said_nil by exact N. reflexivity.
Qed.

(** ** One direction of QPACK as a whole *)
Section Joint.
Variables (p q : limits) (m b : nat) (w : side) (p2 q2 : limits) (b2 : nat).
Let r := opposite w.
Definition sentF (i : inst) (t : list xev) := dl_feed (i_dlane i) (fun sid => said r sid t).
Definition heardF (o : outst) (t : list xev) := dl_feed (o_dlane o) (fun sid => heard w sid t).
Definition hcount (id : nat) (t : list xev) := hcountL (heard r id t).
Definition unread (id : nat) (t : list xev) := skipn (hcount id t) (wsecs p m w id t).
Definition pend (id : nat) (i : inst) := mine id (map fst (i_src i)).

Record JInv (t : list xev) (o : outst) (i : inst) : Prop := {
  j_enc : encoder_ok (o_enc o);
  j_kept : dropped (dynamic (o_enc o)) <= known (o_enc o);
  j_pend : map fst (i_src i) = pending (i_dec i);
  j_sound : sound (i_dec i);
  j_odl : forall sid, o_dlane o = Some sid -> starts_dec (heard w sid t);
  j_idl : forall sid, i_dlane i = Some sid -> starts_dec (said r sid t);
  j_idl2 : forall sid, starts_dec (said r sid t) -> i_dlane i = Some sid;
  j_cancel : forall id, List.In (Cancel id) (sentF i t ++ i_owe i) -> abandoned r id t;
  j_aband : forall id, abandoned r id t -> pend id i = [];
  j_secs : forall id s, List.In s (wsecs p m w id t) -> stream s = id /\ ric s = needed s;
  j_join : exists E', replies (o_enc o) (skipn (length (heardF o t)) (sentF i t) ++ i_owe i) = Some E' /\ known E' = reported (i_dec i) /\
    forall id, ~ abandoned r id t -> mine id (outstanding E') = nonzero (pend id i ++ unread id t) }.

(** The section the reader is to read next on a stream it has not
    abandoned is in the window. *)
Lemma window_now t o i id s : JInv t o i -> maximum (dynamic (o_enc o)) = m ->
  inserted (resident_table (i_dec i)) <= inserted (dynamic (o_enc o)) -> ~ abandoned r id t ->
  nth_error (wsecs p m w id t) (hcount id t) = Some s -> Window m (inserted (resident_table (i_dec i))) (ric s).
Proof.
  intros J M LI A N. destruct (Nat.eq_dec (ric s) 0) as [Z|P]; [left; exact Z|right].
  destruct J as [En Kp _ [_ [Lg _]] _ _ _ _ _ Sc (E' & Re & Kn & Mn)].
  assert (Iu : List.In s (unread id t)) by (unfold unread; rewrite (skipn_nth _ _ _ N); left; reflexivity).
  assert (Is : List.In s (wsecs p m w id t)) by (unfold unread in Iu; rewrite <- (firstn_skipn (hcount id t) (wsecs p m w id t)); apply in_or_app; right; exact Iu).
  destruct (Sc _ _ Is) as [St Rn].
  assert (Io : List.In s (outstanding (o_enc o))).
  { apply (proj1 (proj2 (replies_least _ _ _ Re))). assert (Y : List.In s (mine id (outstanding E'))).
    { rewrite (Mn _ A). apply filter_In. split; [apply in_or_app; right; exact Iu|]. apply negb_true_iff, Nat.eqb_neq. exact P. }
    apply filter_In in Y. exact (proj1 Y). }
  destruct En as [F [_ [Pn _]]]. destruct (Pn _ Io) as [Ra Rf].
  rewrite Rn in P. destruct (minimum_met _ (proj1 (Nat.neq_0_lt_0 _) P)) as (k & Rk & Q).
  destruct (Rf _ Rk) as [D1 D2]. pose proof (entries_few _ F) as Ef. rewrite M in Ef.
  pose proof (proj1 (replies_least _ _ _ Re)) as Kl. unfold actual, inserted in *. rewrite Rn in *. unfold needed in *.
  assert (Pm : 0 < m / 32) by lia.
  split; [|lia]. destruct (Nat.lt_ge_cases m 32) as [C|C]; [|exact C]. rewrite Nat.div_small in Pm by exact C. lia.
Qed.

(** What does not change. *)
Lemma jinv_frame t e o i o' i' : JInv t o i ->
  o_enc o' = o_enc o -> reported (i_dec i') = reported (i_dec i) -> pending (i_dec i') = pending (i_dec i) -> sound (i_dec i') ->
  i_src i' = i_src i -> i_owe i' = i_owe i ->
  ((forall sid, o_dlane o = Some sid -> starts_dec (heard w sid t)) -> forall sid, o_dlane o' = Some sid -> starts_dec (heard w sid (t ++ [e]))) ->
  ((forall sid, i_dlane i = Some sid -> starts_dec (said r sid t)) -> forall sid, i_dlane i' = Some sid -> starts_dec (said r sid (t ++ [e]))) ->
  ((forall sid, starts_dec (said r sid t) -> i_dlane i = Some sid) -> forall sid, starts_dec (said r sid (t ++ [e])) -> i_dlane i' = Some sid) ->
  heardF o' (t ++ [e]) = heardF o t -> sentF i' (t ++ [e]) = sentF i t ->
  (forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) -> (forall id, unread id (t ++ [e]) = unread id t) ->
  (forall id, abandoned r id (t ++ [e]) <-> abandoned r id t) -> JInv (t ++ [e]) o' i'.
Proof.
  intros [En Kp Pd Sd Od Id Id2 Ca Ab Sc Jn] Ee Re Pe Se' Se Oe Hod Hid Hid2 Hf Sf Ws Ur Ae.
  split; rewrite ?Ee, ?Re, ?Pe, ?Se, ?Oe, ?Hf, ?Sf; try assumption.
  - exact (Hod Od).
  - exact (Hid Id).
  - exact (Hid2 Id2).
  - intros id H. apply Ae. exact (Ca _ H).
  - intros id H. unfold pend. rewrite Se. exact (Ab _ (proj1 (Ae id) H)).
  - intros id s0. rewrite Ws. exact (Sc id s0).
  - destruct Jn as (E' & R & K & M). exists E'. split; [exact R|]. split; [exact K|]. intros id N. unfold pend in *. rewrite Ur, Se. apply M. intros A. exact (N (proj2 (Ae id) A)).
Qed.

(** What the other direction gives: the units [w] reads of [r]'s lanes are
    the first ones [r] wrote. *)
Definition Back (t : list xev) := forall sid, (exists pp, Units pp (kind0 sid) (heard w sid t)) /\ (exists pp, Units pp (kind0 sid) (said r sid t)) /\ heard w sid t = firstn (length (heard w sid t)) (said r sid t).

Lemma quiet_lanes x e t : quiet x e = true -> (forall sid, said x sid (t ++ [e]) = said x sid t /\ heard x sid (t ++ [e]) = heard x sid t) /\
  (forall id, abandoned x id (t ++ [e]) <-> abandoned x id t) /\ (forall id cs, sec_of p m x id cs e = []).
Proof.
  intros Q. split; [|split].
  - intros sid. rewrite said_app, heard_app, said_quiet, heard_quiet by exact Q. rewrite !app_nil_r. split; reflexivity.
  - intros id. rewrite abandoned_snoc. split; [intros [A|(f & j & ->)]; [exact A|cbn in Q; rewrite same_side_refl in Q; discriminate Q]|intros A; left; exact A].
  - intros id cs. apply sec_of_nil. intros txt blk fs ->. cbn in Q. rewrite same_side_refl in Q. discriminate Q.
Qed.

(** An event of [w] that changes neither its encoder nor what it heard of
    the feedback. *)
Lemma frame_w t e o i o' : JInv t o i -> quiet r e = true -> o_enc o' = o_enc o -> o_dlane o' = o_dlane o ->
  (forall sid, feed_of (heard w sid [e]) = []) -> (forall id cs, sec_of p m w id cs e = []) -> JInv (t ++ [e]) o' i.
Proof.
  intros Jn Q Ee Ed Fh Sn. destruct (quiet_lanes _ _ t Q) as (L & A & _).
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, Sn; apply app_nil_r).
  pose proof (j_sound _ _ _ Jn) as Sd. apply (jinv_frame _ _ _ _ _ _ Jn Ee); auto.
  - intros Od sid D. rewrite Ed in D. rewrite heard_app. apply starts_dec_app. exact (Od _ D).
  - intros Id sid D. rewrite (proj1 (L sid)). exact (Id _ D).
  - intros Id2 sid S. rewrite (proj1 (L sid)) in S. exact (Id2 _ S).
  - unfold heardF. rewrite Ed. destruct (o_dlane o) as [sid|]; [|reflexivity]. cbn. rewrite heard_app, feed_of_app, Fh, app_nil_r. reflexivity.
  - unfold sentF. destruct (i_dlane i) as [sid|]; [|reflexivity]. cbn. rewrite (proj1 (L sid)). reflexivity.
  - intros id. unfold unread, hcount. rewrite Ws, (proj2 (L id)). reflexivity.
Qed.

(** An event of [r] that changes neither the table's acknowledgments nor
    the sections it has to finish. *)
Lemma frame_r t e o i i' : JInv t o i -> quiet w e = true -> reported (i_dec i') = reported (i_dec i) -> pending (i_dec i') = pending (i_dec i) -> sound (i_dec i') ->
  i_src i' = i_src i -> i_owe i' = i_owe i ->
  ((forall sid, i_dlane i = Some sid -> starts_dec (said r sid t)) -> forall sid, i_dlane i' = Some sid -> starts_dec (said r sid (t ++ [e]))) ->
  ((forall sid, starts_dec (said r sid t) -> i_dlane i = Some sid) -> forall sid, starts_dec (said r sid (t ++ [e])) -> i_dlane i' = Some sid) ->
  sentF i' (t ++ [e]) = sentF i t -> (forall id, hcountL (heard r id [e]) = 0) -> (forall id, abandoned r id (t ++ [e]) <-> abandoned r id t) -> JInv (t ++ [e]) o i'.
Proof.
  intros Jn Q Re Pe Se' Se Oe Hid Hid2 Sf Hc Ae. destruct (quiet_lanes _ _ t Q) as (L & _ & Sn).
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, Sn; apply app_nil_r).
  apply (jinv_frame _ _ _ _ _ _ Jn eq_refl); auto.
  - intros Od sid D. rewrite (proj2 (L sid)). exact (Od _ D).
  - unfold heardF. destruct (o_dlane o) as [sid|]; [|reflexivity]. cbn. rewrite (proj2 (L sid)). reflexivity.
  - intros id. unfold unread, hcount. rewrite Ws, heard_app, hcountL_app, Hc, Nat.add_0_r. reflexivity.
Qed.

Section Step.
Variables (t : list xev) (e : xev) (o o' : outst) (i i' : inst) (st : ist).
Hypotheses (J : JInv t o i) (O : Out p q m b w t o) (I : In_ p2 q2 m b2 r t i)
  (OS : OStep p q w o e o') (IS : IStep p2 q2 r t i e i')
  (X' : XRun (t ++ [e]) st) (O' : Out p q m b w (t ++ [e]) o') (I' : In_ p2 q2 m b2 r (t ++ [e]) i')
  (Bk : Back t) (Bk' : Back (t ++ [e])) (Fi : Final r (t ++ [e])).

Lemma s_ua' sid : heard r sid (t ++ [e]) = firstn (length (heard r sid (t ++ [e]))) (said w sid (t ++ [e])).
Proof. exact (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ X' O' I' sid). Qed.
Lemma s_ua sid : heard r sid t = firstn (length (heard r sid t)) (said w sid t).
Proof. destruct (xrun_prefix _ _ _ X') as [s0 X]. exact (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ X O I sid). Qed.
Lemma s_max : maximum (dynamic (o_enc o)) = m /\ maximum (resident_table (i_dec i)) = m.
Proof.
  destruct (out_inv _ _ _ _ _ _ _ O) as [Bo _ _ _]. destruct (in_inv _ _ _ _ _ _ _ I) as [Bi _ _ _].
  rewrite (built_maximum _ _ _ Bo), (built_maximum _ _ _ Bi). split; reflexivity.
Qed.
Lemma s_li : inserted (resident_table (i_dec i)) <= inserted (dynamic (o_enc o)).
Proof.
  destruct (xrun_prefix _ _ _ X') as [s0 X]. destruct (ins_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ X O I) as [z Z].
  destruct (out_inv _ _ _ _ _ _ _ O) as [Bo _ _ _]. destruct (in_inv _ _ _ _ _ _ _ I) as [Bi _ _ _].
  rewrite (built_count _ _ _ Bo), (built_count _ _ _ Bi), Z. apply count_prefix.
Qed.
Lemma s_pf : exists z, sentF i t = heardF o t ++ z.
Proof.
  unfold sentF, heardF. destruct (o_dlane o) as [sid|] eqn:D; [|exists (sentF i t); reflexivity]. cbn.
  pose proof (j_odl _ _ _ J _ D) as H. destruct (Bk sid) as (_ & _ & U). rewrite U in H |- *.
  rewrite (j_idl2 _ _ _ J _ (starts_dec_firstn _ _ H)). cbn. apply feed_firstn.
Qed.
Lemma hcountL_firstn n l : hcountL (firstn n l) <= hcountL l.
Proof. rewrite <- (firstn_skipn n l) at 2. rewrite hcountL_app. lia. Qed.
Lemma s_hc id : hcount id t <= length (wsecs p m w id t).
Proof. unfold hcount. rewrite (wsecs_count _ _ _ _ _ _ _ O), s_ua. apply hcountL_firstn. Qed.

Lemma in_skipn' {A : Type} n (l : list A) x : List.In x (skipn n l) -> List.In x l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact H. Qed.
Lemma ric_said_w sid0 txt u fs : e = XSay w sid0 txt u fs -> quiet r e = true.
Proof. intros ->. cbn. change r with (opposite w). rewrite (proj1 (ss_opp w)). reflexivity. Qed.
Lemma ric_read_w sid0 txt u : e = XRead w sid0 txt u -> quiet r e = true.
Proof. intros ->. cbn. change r with (opposite w). rewrite (proj1 (ss_opp w)). reflexivity. Qed.

(** [w] reads the type of the reader's decoder stream. *)
Lemma case_dtype sid txt ty : e = XRead w sid txt (UType ty) -> is_dec ty = true -> o_dlane o = None -> o_enc o' = o_enc o -> o_dlane o' = Some sid -> i' = i ->
  JInv (t ++ [e]) o' i'.
Proof.
  intros Ee D N Ec Ed Hi. rewrite Hi. pose proof (ric_read_w _ _ _ Ee) as Q. destruct (quiet_lanes _ _ t Q) as (L & A & _).
  assert (Z : heard w sid t = []).
  { destruct (Bk' sid) as ((pp & U) & _). rewrite Ee, heard_snoc_read, same_side_refl, Nat.eqb_refl in U. exact (type_first _ _ _ _ _ U). }
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, sec_of_nil; [apply app_nil_r|intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc]).
  pose proof (j_sound _ _ _ J) as Sd. apply (jinv_frame _ _ _ _ _ _ J Ec); auto.
  - intros _ sid' D'. rewrite Ed in D'. injection D' as <-. rewrite Ee, heard_snoc_read, same_side_refl, Nat.eqb_refl, Z. exists txt, ty, []. auto.
  - intros Id sid' D'. rewrite (proj1 (L sid')). exact (Id _ D').
  - intros Id2 sid' S. rewrite (proj1 (L sid')) in S. exact (Id2 _ S).
  - unfold heardF. rewrite Ed, N. cbn. rewrite Ee, heard_snoc_read, same_side_refl, Nat.eqb_refl, Z. reflexivity.
  - unfold sentF. destruct (i_dlane i) as [sid'|]; [|reflexivity]. cbn. rewrite (proj1 (L sid')). reflexivity.
  - intros id. unfold unread, hcount. rewrite Ws, (proj2 (L id)). reflexivity.
Qed.

(** [w] writes an encoder instruction. *)
Lemma case_ins sid txt c e' : e = XSay w sid txt (UIns c) None -> update (o_enc o) c e' -> o_enc o' = e' -> o_dlane o' = o_dlane o -> i' = i ->
  JInv (t ++ [e]) o' i'.
Proof.
  intros Ee U Ec Ed Hi. rewrite Hi. pose proof (ric_said_w _ _ _ _ Ee) as Q. destruct (quiet_lanes _ _ t Q) as (L & A & _).
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, sec_of_nil; [apply app_nil_r|intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc]).
  assert (Hw : forall sid', heard w sid' (t ++ [e]) = heard w sid' t) by (intros sid'; rewrite Ee, heard_app; cbn; apply app_nil_r).
  assert (Hf : heardF o' (t ++ [e]) = heardF o t) by (unfold heardF; rewrite Ed; destruct (o_dlane o); cbn; rewrite ?Hw; reflexivity).
  assert (Sf : sentF i (t ++ [e]) = sentF i t) by (unfold sentF; destruct (i_dlane i); cbn; rewrite ?(proj1 (L _)); reflexivity).
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  pose proof U as [_ (t' & Ap & _ & Ee')]. split; rewrite ?Ec, ?Hf, ?Sf; auto.
  - exact (encoder_preserved _ _ En (change _ _ c U)).
  - exact (evictions_kept _ _ _ U Kp).
  - intros sid' D. rewrite Ed in D. rewrite Hw. exact (Od _ D).
  - intros sid' D. rewrite (proj1 (L sid')). exact (Id _ D).
  - intros sid' S. rewrite (proj1 (L sid')) in S. exact (Id2 _ S).
  - intros id H. apply A. exact (Ca _ H).
  - intros id H. exact (Ab _ (proj1 (A id) H)).
  - intros id s0. rewrite Ws. exact (Sc id s0).
  - exists (with_table E' t'). rewrite Ee'. split; [apply (replies_table _ _ _ _ Re); exact (insertion_monotone _ _ _ Ap)|]. split; [exact Kn|].
    intros id N. unfold unread, hcount. rewrite Ws, (proj2 (L id)). apply Mn. intros Ab'. exact (N (proj2 (A id) Ab')).
Qed.

(** [w] writes a HEADERS frame. *)
Lemma case_head sid txt blk s fs e' : e = XSay w sid txt (UFrame (FHeaders blk)) (Some fs) -> parse_section p (dynamic (o_enc o)) sid blk = Some s ->
  emit (o_enc o) s fs e' -> o_enc o' = e' -> o_dlane o' = o_dlane o -> i' = i -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee P Em Ec Ed Hi. rewrite Hi. pose proof (ric_said_w _ _ _ _ Ee) as Q. destruct (quiet_lanes _ _ t Q) as (L & A & _).
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t ++ if sid =? id then [s] else []).
  { intros id. rewrite wsecs_snoc, Ee. destruct (out_inv _ _ _ _ _ _ _ O) as [Bo _ _ _]. cbn. rewrite same_side_refl, (built_build _ _ _ Bo). cbn.
    destruct (sid =? id) eqn:Si; [|reflexivity]. apply Nat.eqb_eq in Si. subst id. rewrite P. reflexivity. }
  assert (Ur : forall id, unread id (t ++ [e]) = unread id t ++ if sid =? id then [s] else []).
  { intros id. unfold unread, hcount. rewrite Ws, (proj2 (L id)), skipn_app. replace (hcountL (heard r id t) - length (wsecs p m w id t)) with 0 by (pose proof (s_hc id); unfold hcount in *; lia). reflexivity. }
  assert (Hw : forall sid', heard w sid' (t ++ [e]) = heard w sid' t) by (intros sid'; rewrite Ee, heard_app; cbn; apply app_nil_r).
  assert (Hf : heardF o' (t ++ [e]) = heardF o t) by (unfold heardF; rewrite Ed; destruct (o_dlane o); cbn; rewrite ?Hw; reflexivity).
  assert (Sf : sentF i (t ++ [e]) = sentF i t) by (unfold sentF; destruct (i_dlane i); cbn; rewrite ?(proj1 (L _)); reflexivity).
  pose proof (parse_stream _ _ _ _ _ P) as Ps.
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  pose proof Em as (Rn & _ & _ & Ee'). split; rewrite ?Ec, ?Hf, ?Sf; auto.
  - exact (encoder_preserved _ _ En (fields _ _ s fs Em)).
  - rewrite Ee'. exact Kp.
  - intros sid' D. rewrite Ed in D. rewrite Hw. exact (Od _ D).
  - intros sid' D. rewrite (proj1 (L sid')). exact (Id _ D).
  - intros sid' S. rewrite (proj1 (L sid')) in S. exact (Id2 _ S).
  - intros id H. apply A. exact (Ca _ H).
  - intros id H. exact (Ab _ (proj1 (A id) H)).
  - intros id s0. rewrite Ws. intros Y. apply in_app_or in Y as [Y|Y]; [exact (Sc id s0 Y)|]. destruct (sid =? id) eqn:Si; [|destruct Y].
    destruct Y as [<-|[]]. apply Nat.eqb_eq in Si. subst. auto.
  - rewrite Ee'. unfold remember. destruct (ric s =? 0) eqn:Z.
    + exists E'. split; [destruct (o_enc o); exact Re|]. split; [exact Kn|]. intros id N. rewrite Ur. rewrite app_assoc, nonzero_app.
      replace (nonzero (if sid =? id then [s] else [])) with (@nil section) by (destruct (sid =? id); cbn; rewrite ?Z; reflexivity). rewrite app_nil_r.
      apply Mn. intros Ab'. exact (N (proj2 (A id) Ab')).
    + pose proof (replies_push _ s _ _ Re) as Rp. unfold push in Rp. rewrite Ps in Rp.
      eexists. split; [exact Rp|]. split; [destruct (cancels sid _); exact Kn|].
      intros id N. assert (N' : ~ abandoned r id t) by (intros Ab'; exact (N (proj2 (A id) Ab'))). rewrite Ur. rewrite app_assoc, nonzero_app.
      destruct (Nat.eq_dec sid id) as [<-|Nq].
      * rewrite Nat.eqb_refl. replace (cancels sid (skipn (length (heardF o t)) (sentF i t) ++ i_owe i)) with false.
        -- cbn [outstanding]. rewrite mine_app, (Mn _ N'). replace (mine sid [s]) with [s] by (unfold mine; cbn; rewrite Ps, Nat.eqb_refl; reflexivity).
           replace (nonzero [s]) with [s] by (unfold nonzero; cbn; rewrite Z; reflexivity). reflexivity.
        -- symmetry. apply not_true_iff_false. intros Cn. apply existsb_exists in Cn as ([ | id' | ] & Y & Cq); try discriminate Cq.
           apply Nat.eqb_eq in Cq. subst id'. apply N'. apply Ca. apply in_app_or in Y as [Y|Y]; apply in_or_app; [left; exact (in_skipn' _ _ _ Y)|right; exact Y].
      * replace (sid =? id) with false by (symmetry; apply Nat.eqb_neq; exact Nq). cbn [nonzero filter]. rewrite app_nil_r, <- (Mn _ N').
        destruct (cancels sid _); [reflexivity|]. cbn [outstanding]. rewrite mine_app.
        replace (mine id [s]) with (@nil section) by (unfold mine; cbn; rewrite Ps; replace (sid =? id) with false by (symmetry; apply Nat.eqb_neq; exact Nq); reflexivity). apply app_nil_r.
Qed.

(** [w] reads a unit of feedback. *)
Lemma case_rfeed sid txt f e' : e = XRead w sid txt (UFeed f) -> o_dlane o = Some sid -> respond (o_enc o) f = Some e' ->
  o_enc o' = e' -> o_dlane o' = o_dlane o -> i' = i -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee D Rs Ec Ed Hi. rewrite Hi. pose proof (ric_read_w _ _ _ Ee) as Q. destruct (quiet_lanes _ _ t Q) as (L & A & _).
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, sec_of_nil; [apply app_nil_r|intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc]).
  assert (Hw : heard w sid (t ++ [e]) = heard w sid t ++ [(txt, UFeed f)]) by (rewrite Ee, heard_snoc_read, same_side_refl, Nat.eqb_refl; reflexivity).
  assert (Hw' : forall sid', sid' <> sid -> heard w sid' (t ++ [e]) = heard w sid' t).
  { intros sid' Nq. rewrite Ee, heard_snoc_read, same_side_refl. replace (sid =? sid') with false by (symmetry; apply Nat.eqb_neq; auto). apply app_nil_r. }
  assert (Dl : i_dlane i = Some sid).
  { apply (j_idl2 _ _ _ J). pose proof (j_odl _ _ _ J _ D) as H. destruct (Bk sid) as (_ & _ & U). rewrite U in H. exact (starts_dec_firstn _ _ H). }
  assert (Hf : heardF o' (t ++ [e]) = heardF o t ++ [f]) by (unfold heardF; rewrite Ed, D; cbn; rewrite Hw, feed_of_app; reflexivity).
  assert (Sf : sentF i (t ++ [e]) = sentF i t) by (unfold sentF; destruct (i_dlane i); cbn; rewrite ?(proj1 (L _)); reflexivity).
  assert (Pz : exists z, sentF i t = heardF o t ++ f :: z).
  { destruct (Bk' sid) as (_ & _ & U). rewrite (proj1 (L sid)), Hw in U. unfold sentF, heardF. rewrite Dl, D. cbn [dl_feed].
    destruct (feed_firstn (length (heard w sid t ++ [(txt, UFeed f)])) (said r sid t)) as [z Z]. exists z. rewrite Z, <- U, feed_of_app.
    cbn. rewrite <- app_assoc. reflexivity. }
  destruct Pz as [z Pz].
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  pose proof (feedback_progress _ _ _ Rs) as (Kg & _ & Dy & _). split; rewrite ?Ec, ?Hf, ?Sf; auto.
  - exact (encoder_preserved _ _ En (signal _ _ f Rs)).
  - rewrite Dy. lia.
  - intros sid' D'. rewrite Ed in D'. destruct (Nat.eq_dec sid' sid) as [->|Nq]; [rewrite Hw; apply starts_dec_app; exact (Od _ D')|rewrite (Hw' _ Nq); exact (Od _ D')].
  - intros sid' D'. rewrite (proj1 (L sid')). exact (Id _ D').
  - intros sid' S. rewrite (proj1 (L sid')) in S. exact (Id2 _ S).
  - intros id H. apply A. exact (Ca _ H).
  - intros id H. exact (Ab _ (proj1 (A id) H)).
  - intros id s0. rewrite Ws. exact (Sc id s0).
  - exists E'. rewrite Pz in Re |- *. rewrite skipn_app, Nat.sub_diag, skipn_all in Re. cbn [app skipn replies] in Re. rewrite Rs in Re.
    rewrite ?length_app, ?skipn_app. rewrite (skipn_all2 (heardF o t)) by (cbn; lia).
    replace (length (heardF o t) + length [f] - length (heardF o t)) with 1 by (cbn; lia). cbn [app skipn]. split; [exact Re|]. split; [exact Kn|].
    intros id N. unfold unread, hcount. rewrite Ws, (proj2 (L id)). apply Mn. intros Ab'. exact (N (proj2 (A id) Ab')).
Qed.

Lemma qw_say sid0 txt u fs : e = XSay r sid0 txt u fs -> quiet w e = true.
Proof. intros ->. cbn. change r with (opposite w). rewrite (proj2 (ss_opp w)). reflexivity. Qed.
Lemma qw_read sid0 txt u : e = XRead r sid0 txt u -> quiet w e = true.
Proof. intros ->. cbn. change r with (opposite w). rewrite (proj2 (ss_opp w)). reflexivity. Qed.
Lemma qw_dec op j : e = XDec r op j -> quiet w e = true.
Proof. intros ->. cbn. change r with (opposite w). rewrite (proj2 (ss_opp w)). reflexivity. Qed.
Lemma ab_other : (forall id f j, e <> XDec r (Abandon id f) j) -> forall id, abandoned r id (t ++ [e]) <-> abandoned r id t.
Proof. intros N id. rewrite abandoned_snoc. split; [intros [A|(f & j & Ej)]; [exact A|exfalso; exact (N _ _ _ Ej)]|intros A; left; exact A]. Qed.

(** [r] reads a unit other than a HEADERS frame. *)
Lemma case_rread sid txt u : e = XRead r sid txt u -> is_hd (txt, u) = false -> o' = o ->
  reported (i_dec i') = reported (i_dec i) -> pending (i_dec i') = pending (i_dec i) -> sound (i_dec i') ->
  i_src i' = i_src i -> i_owe i' = i_owe i -> i_dlane i' = i_dlane i -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee Hd Eo Re Pe Se' Se Oe De. rewrite Eo.
  assert (Sr : forall sid', said r sid' (t ++ [e]) = said r sid' t) by (intros sid'; rewrite Ee, said_app; cbn; apply app_nil_r).
  apply (frame_r _ _ _ _ _ J (qw_read _ _ _ Ee)); auto.
  - intros Id sid' D. rewrite Sr. rewrite De in D. exact (Id _ D).
  - intros Id2 sid' S. rewrite Sr in S. rewrite De. exact (Id2 _ S).
  - unfold sentF. rewrite De. destruct (i_dlane i); cbn; rewrite ?Sr; reflexivity.
  - intros id. rewrite Ee, heard_one. destruct (same_side r r && (sid =? id)); [|reflexivity]. unfold hcountL. cbn. rewrite Hd. reflexivity.
  - apply ab_other. intros ? ? ? Hc. rewrite Ee in Hc. discriminate Hc.
Qed.

(** [r] writes a unit on one of its lanes, other than feedback. *)
Lemma case_rsay sid txt u fs : e = XSay r sid txt u fs -> no_feed u = true -> o' = o ->
  i_dec i' = i_dec i -> i_src i' = i_src i -> i_owe i' = i_owe i ->
  ((forall sid', i_dlane i = Some sid' -> starts_dec (said r sid' t)) -> forall sid', i_dlane i' = Some sid' -> starts_dec (said r sid' (t ++ [e]))) ->
  ((forall sid', starts_dec (said r sid' t) -> i_dlane i = Some sid') -> forall sid', starts_dec (said r sid' (t ++ [e])) -> i_dlane i' = Some sid') ->
  sentF i' (t ++ [e]) = sentF i t -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee Nf Eo De Se Oe Hid Hid2 Sf. rewrite Eo.
  apply (frame_r _ _ _ _ _ J (qw_say _ _ _ _ Ee)); rewrite ?De; auto.
  - exact (j_sound _ _ _ J).
  - intros id. rewrite Ee. reflexivity.
  - apply ab_other. intros ? ? ? Hc. rewrite Ee in Hc. discriminate Hc.
Qed.

(** What [r] reads when it reads a HEADERS frame: the frame [w] wrote
    there, and its section is in the window. *)
Lemma read_window sid txt blk : e = XRead r sid txt (UFrame (FHeaders blk)) ->
  exists u1 u2 fs tb s, t = u1 ++ XSay w sid txt (UFrame (FHeaders blk)) fs :: u2 /\ length (said w sid u1) = length (heard r sid t) /\
    Built (start m) (said_ins w u1) tb /\ parse_section p tb sid blk = Some s /\ nth_error (wsecs p m w sid t) (hcount sid t) = Some s /\
    ~ abandoned r sid t /\ Window m (inserted (resident_table (i_dec i))) (ric s).
Proof.
  intros Ee.
  assert (Na : ~ abandoned r sid t).
  { intros (f & j & Y). apply in_split in Y as (t1 & t2 & Et). apply (Fi t1 (t2 ++ [e]) sid f j txt blk).
    - rewrite Et, <- app_assoc. reflexivity.
    - rewrite Ee. apply in_or_app. right. left. reflexivity. }
  assert (Sw : said w sid (t ++ [e]) = said w sid t) by (rewrite Ee, said_app; cbn; apply app_nil_r).
  assert (Hr : heard r sid (t ++ [e]) = heard r sid t ++ [(txt, UFrame (FHeaders blk))]) by (rewrite Ee, heard_snoc_read, same_side_refl, Nat.eqb_refl; reflexivity).
  pose proof (s_ua' sid) as U'. rewrite Hr, Sw in U'.
  assert (Nt : nth_error (said w sid t) (length (heard r sid t)) = Some (txt, UFrame (FHeaders blk))).
  { apply (nth_firstn (length (heard r sid t ++ [(txt, UFrame (FHeaders blk))]))). rewrite <- U', nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct (nth_error_split _ _ Nt) as (l1 & l2 & El & Ll).
  assert (H1 : heard r sid t = l1).
  { rewrite (s_ua sid), El, <- Ll, firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. reflexivity. }
  assert (Lw : hcount sid t < length (wsecs p m w sid t)).
  { unfold hcount. rewrite (wsecs_count _ _ _ _ _ _ _ O), El, hcountL_app, H1. change (hcountL ((txt, UFrame (FHeaders blk)) :: l2)) with (S (hcountL l2)). lia. }
  apply nth_error_Some in Lw. destruct (nth_error (wsecs p m w sid t) (hcount sid t)) as [sw|] eqn:Nw; [|contradiction]. clear Lw.
  destruct (wsecs_entry _ _ _ _ _ _ _ Nw) as (u1 & u2 & txt' & blk' & fs & tb & Et & Lu & Bt & Pt).
  assert (Hu : hcountL (said w sid u1) = hcount sid t).
  { rewrite <- Lu. assert (Op : exists o1, Out p q m b w u1 o1) by (rewrite Et in O; exact (out_prefix _ _ _ _ _ _ _ _ O)).
    destruct Op as [o1 Op]. symmetry. exact (wsecs_count _ _ _ _ _ _ _ Op sid). }
  assert (Es : said w sid t = said w sid u1 ++ (txt', UFrame (FHeaders blk')) :: said w sid u2).
  { rewrite Et, said_app. change (XSay w sid txt' (UFrame (FHeaders blk')) fs :: u2) with ([XSay w sid txt' (UFrame (FHeaders blk')) fs] ++ u2).
    rewrite said_app, said_one, same_side_refl, Nat.eqb_refl. reflexivity. }
  assert (Eu : said w sid u1 = l1).
  { apply (hd_pos_unique (said w sid t) _ _ _ _ _ _ Es El); [reflexivity|reflexivity|]. rewrite Hu. unfold hcount. rewrite H1. reflexivity. }
  rewrite Es, Eu in El. apply app_inv_head in El. injection El as -> -> _.
  exists u1, u2, fs, tb, sw. split; [exact Et|]. split; [rewrite Eu, H1; reflexivity|]. split; [exact Bt|]. split; [exact Pt|]. split; [first [exact Nw|reflexivity]|]. split; [exact Na|].
  exact (window_now _ _ _ _ _ J (proj1 s_max) s_li Na Nw).
Qed.

(** [r] reads a HEADERS frame. *)
Lemma case_rhead sid txt blk s d' : e = XRead r sid txt (UFrame (FHeaders blk)) -> parse_section p2 (resident_table (i_dec i)) sid blk = Some s ->
  decoder_step (i_dec i) (Begin s) d' -> o' = o -> i_dec i' = d' -> i_src i' = i_src i ++ [(s, length (heard r sid t))] -> i_owe i' = i_owe i -> i_dlane i' = i_dlane i ->
  JInv (t ++ [e]) o' i'.
Proof.
  intros Ee P Dc Eo Ed Es Eo' Dl. rewrite Eo.
  destruct (read_window _ _ _ Ee) as (u1 & u2 & fs & tb & sw & Et & Lu & Bt & Pt & Nw & Na & Wd).
  assert (Sm : s = sw).
  { apply (same_parse p p2 tb (resident_table (i_dec i)) sid blk sw s Pt P). rewrite (built_maximum _ _ _ Bt), (proj2 s_max). split; [reflexivity|exact Wd]. }
  subst sw. pose proof (parse_stream _ _ _ _ _ P) as Ps.
  assert (Sr : forall sid', said r sid' (t ++ [e]) = said r sid' t) by (intros sid'; rewrite Ee, said_app; cbn; apply app_nil_r).
  assert (Hw : forall sid', heard w sid' (t ++ [e]) = heard w sid' t).
  { intros sid'. rewrite Ee, heard_app, heard_one. change r with (opposite w). rewrite (proj2 (ss_opp w)). apply app_nil_r. }
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, sec_of_nil; [apply app_nil_r|intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc]).
  assert (A : forall id, abandoned r id (t ++ [e]) <-> abandoned r id t) by (apply ab_other; intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc).
  assert (Hc : forall id, hcount id (t ++ [e]) = hcount id t + if sid =? id then 1 else 0).
  { intros id. unfold hcount. rewrite Ee, heard_snoc_read, same_side_refl, hcountL_app. destruct (sid =? id); reflexivity. }
  assert (Hf : heardF o (t ++ [e]) = heardF o t) by (unfold heardF; destruct (o_dlane o); cbn [dl_feed]; rewrite ?Hw; reflexivity).
  assert (Sf : sentF i' (t ++ [e]) = sentF i t) by (unfold sentF; rewrite Dl; destruct (i_dlane i); cbn [dl_feed]; rewrite ?Sr; reflexivity).
  assert (Pn : pending d' = pending (i_dec i) ++ [s] /\ reported d' = reported (i_dec i)).
  { inversion Dc as [s0 d0 Eq| | | |]; subst. unfold enqueue in Eq. destruct (_ <=? _); [|discriminate]. injection Eq as <-. split; reflexivity. }
  assert (Pd' : forall id, pend id i' = pend id i ++ if sid =? id then [s] else []).
  { intros id. unfold pend. rewrite Es, map_app, mine_app. cbn. unfold mine at 2. cbn. rewrite Ps, (Nat.eqb_sym sid id). destruct (id =? sid); reflexivity. }
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  split; rewrite ?Hf, ?Sf, ?Ed, ?Eo'; auto.
  - rewrite Es, map_app, Pd, (proj1 Pn). reflexivity.
  - exact (decoder_preserved _ _ _ Sd Dc).
  - intros sid' D. rewrite Hw. exact (Od _ D).
  - intros sid' D. rewrite Sr. rewrite Dl in D. exact (Id _ D).
  - intros sid' S0. rewrite Sr in S0. rewrite Dl. exact (Id2 _ S0).
  - intros id H. apply A. exact (Ca _ H).
  - intros id H. apply A in H. rewrite Pd', (Ab _ H). destruct (Nat.eq_dec sid id) as [<-|Nq]; [contradiction|]. replace (sid =? id) with false by (symmetry; apply Nat.eqb_neq; exact Nq). reflexivity.
  - intros id s0. rewrite Ws. exact (Sc id s0).
  - exists E'. split; [exact Re|]. split; [rewrite (proj2 Pn); exact Kn|]. intros id N. apply (proj1 (not_iff_compat (A id))) in N.
    rewrite Pd'. unfold unread. rewrite Hc, Ws. destruct (Nat.eq_dec sid id) as [<-|Nq].
    + rewrite Nat.eqb_refl, Nat.add_1_r, (Mn _ N). unfold unread. rewrite (skipn_nth _ _ _ Nw), <- app_assoc. reflexivity.
    + replace (sid =? id) with false by (symmetry; apply Nat.eqb_neq; exact Nq). rewrite app_nil_r, Nat.add_0_r. exact (Mn _ N).
Qed.

Lemma dec_quiet op j : e = XDec r op j ->
  (forall sid, said r sid (t ++ [e]) = said r sid t /\ heard r sid (t ++ [e]) = heard r sid t /\ heard w sid (t ++ [e]) = heard w sid t) /\
  (forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) /\ heardF o (t ++ [e]) = heardF o t /\ forall i0, sentF i0 (t ++ [e]) = sentF i0 t.
Proof.
  intros Ee. assert (L : forall sid, said r sid (t ++ [e]) = said r sid t /\ heard r sid (t ++ [e]) = heard r sid t /\ heard w sid (t ++ [e]) = heard w sid t).
  { intros sid. rewrite Ee, !said_app, !heard_app. cbn. rewrite !app_nil_r. auto. }
  split; [exact L|]. split; [intros id; rewrite wsecs_snoc, sec_of_nil; [apply app_nil_r|intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc]|].
  split; [unfold heardF; destruct (o_dlane o); cbn [dl_feed]; rewrite ?(proj2 (proj2 (L _))); reflexivity|].
  intros i0. unfold sentF. destruct (i_dlane i0); cbn [dl_feed]; rewrite ?(proj1 (L _)); reflexivity.
Qed.

(** [r]'s decoder delivers a section, and acknowledges it if it has
    references. *)
Lemma case_deliver s fs f j rest d' : e = XDec r (Deliver s fs f) j -> take_src (stream s) (i_src i) = Some ((s, j), rest) ->
  decoder_step (i_dec i) (Deliver s fs f) d' -> o' = o -> i_dec i' = d' -> i_src i' = rest -> i_owe i' = i_owe i ++ owed f -> i_dlane i' = i_dlane i ->
  JInv (t ++ [e]) o' i'.
Proof.
  intros Ee T Dc Eo Ed Es Eo' Dl. rewrite Eo. destruct (dec_quiet _ _ Ee) as (L & Ws & Hf & Sf).
  assert (Si : sentF i' t = sentF i t) by (unfold sentF; rewrite Dl; reflexivity).
  assert (A : forall id, abandoned r id (t ++ [e]) <-> abandoned r id t) by (apply ab_other; intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc).
  destruct (deliver_inv _ _ _ _ _ Dc) as (rest0 & Tf & -> & ->).
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  pose proof (take_src_first _ _ _ _ T) as Tm. rewrite Pd, Tf in Tm. injection Tm as Er. cbn [fst] in Er.
  assert (Pm : pend (stream s) i = s :: pend (stream s) i' /\ forall k, k <> (stream s) -> pend k i' = pend k i).
  { unfold pend. rewrite Es, Pd, <- Er. destruct (take_first_mine _ _ _ _ Tf) as [M1 M2]. split; [exact M1|]. intros k Nk. exact (M2 _ Nk). }
  destruct Pm as [P1 P2].
  assert (Na : ~ abandoned r (stream s) t) by (intros Ab'; rewrite (Ab _ Ab') in P1; discriminate P1).
  split; rewrite ?Sf, ?Si, ?Ed, ?Eo', ?Dl; auto.
  - rewrite Es. cbn [pending]. rewrite Er. reflexivity.
  - exact (decoder_preserved _ _ _ Sd Dc).
  - intros sid' D. rewrite (proj2 (proj2 (L sid'))). exact (Od _ D).
  - intros sid' D. rewrite (proj1 (L sid')). exact (Id _ D).
  - intros sid' S0. rewrite (proj1 (L sid')) in S0. exact (Id2 _ S0).
  - intros id H. apply A. apply Ca. rewrite app_assoc in H. apply in_app_or in H as [H|H]; [exact H|]. unfold owed, acknowledge in H.
    destruct (ric s =? 0); [destruct H|]. destruct H as [Hc|[]]. discriminate Hc.
  - intros id H. apply A in H. destruct (Nat.eq_dec id (stream s)) as [->|Nk]; [contradiction|]. rewrite (P2 _ Nk). exact (Ab _ H).
  - intros id s1. rewrite Ws. exact (Sc id s1).
  - rewrite Hf, app_assoc, replies_app, Re. unfold owed, acknowledge. destruct (ric s =? 0) eqn:Z.
    + exists E'. split; [reflexivity|]. cbn [reported]. apply Nat.eqb_eq in Z. rewrite Z, Nat.max_0_r. split; [exact Kn|].
      intros id N. apply (proj1 (not_iff_compat (A id))) in N. unfold unread, hcount in *. rewrite Ws, (proj1 (proj2 (L id))).
      destruct (Nat.eq_dec id (stream s)) as [->|Nk].
      * rewrite (Mn _ N), P1. cbn. rewrite Z. reflexivity.
      * rewrite (P2 _ Nk). exact (Mn _ N).
    + assert (M0 : mine (stream s) (outstanding E') = s :: nonzero (pend (stream s) i' ++ unread (stream s) t)) by (rewrite (Mn _ Na), P1; cbn; rewrite Z; reflexivity).
      destruct (mine_take _ _ _ _ M0) as [ro Ro]. destruct (take_first_mine _ _ _ _ Ro) as [Q1 Q2].
      cbn [replies respond]. rewrite Ro. eexists. split; [reflexivity|]. cbn [known reported]. split; [rewrite Kn; reflexivity|].
      intros id N. apply (proj1 (not_iff_compat (A id))) in N. cbn [outstanding]. unfold unread, hcount in *. rewrite Ws, (proj1 (proj2 (L id))).
      destruct (Nat.eq_dec id (stream s)) as [->|Nk].
      * rewrite M0 in Q1. injection Q1 as Q1. symmetry. exact Q1.
      * rewrite (Q2 _ Nk), (P2 _ Nk). exact (Mn _ N).
Qed.

(** [r]'s decoder abandons a stream, and owes a Stream Cancellation. *)
Lemma case_abandon id f j d' : e = XDec r (Abandon id f) j -> decoder_step (i_dec i) (Abandon id f) d' -> o' = o -> i_dec i' = d' ->
  i_src i' = filter (fun x => negb (stream (fst x) =? id)) (i_src i) -> i_owe i' = i_owe i ++ owed f -> i_dlane i' = i_dlane i -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee Dc Eo Ed Es Eo' Dl. rewrite Eo. destruct (dec_quiet _ _ Ee) as (L & Ws & Hf & Sf).
  assert (Si : sentF i' t = sentF i t) by (unfold sentF; rewrite Dl; reflexivity).
  assert (A : forall k, abandoned r k (t ++ [e]) <-> abandoned r k t \/ k = id).
  { intros k. rewrite abandoned_snoc. split; [intros [H|(f' & j' & Ef)]; [left; exact H|right; rewrite Ee in Ef; injection Ef as -> _ _; reflexivity]|].
    intros [H| ->]; [left; exact H|right; exists f, j; exact Ee]. }
  destruct (abandon_inv _ _ _ _ Dc) as [Ec ->].
  assert (Pd' : forall k, pend k i' = if k =? id then [] else pend k i).
  { intros k. unfold pend. rewrite Es, map_remove. destruct (k =? id) eqn:K; [apply Nat.eqb_eq in K as ->; apply mine_remove_same|]. apply Nat.eqb_neq in K. exact (mine_remove _ _ _ K). }
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  split; rewrite ?Sf, ?Si, ?Ed, ?Eo', ?Dl; auto.
  - rewrite Es, map_remove, Pd. reflexivity.
  - exact (decoder_preserved _ _ _ Sd Dc).
  - intros sid' D. rewrite (proj2 (proj2 (L sid'))). exact (Od _ D).
  - intros sid' D. rewrite (proj1 (L sid')). exact (Id _ D).
  - intros sid' S0. rewrite (proj1 (L sid')) in S0. exact (Id2 _ S0).
  - intros k H. apply A. rewrite app_assoc in H. apply in_app_or in H as [H|H]; [left; exact (Ca _ H)|]. right. destruct f as [g|]; [|destruct H].
    destruct H as [Hg|[]]. destruct Ec as [Ec|[_ Ec]]; [|discriminate Ec]. injection Ec as Eg. subst g. injection Hg as Hk. symmetry. exact Hk.
  - intros k H. rewrite Pd'. destruct (k =? id) eqn:K; [reflexivity|]. apply A in H as [H| ->]; [exact (Ab _ H)|rewrite Nat.eqb_refl in K; discriminate K].
  - intros k s1. rewrite Ws. exact (Sc k s1).
  - rewrite Hf, app_assoc, replies_app, Re. destruct Ec as [->|[_ ->]]; cbn [owed replies respond].
    + eexists. split; [reflexivity|]. split; [exact Kn|]. intros k N. cbn [outstanding]. assert (Nk : k <> id) by (intros ->; apply N, A; right; reflexivity).
      rewrite (mine_remove _ _ _ Nk), Pd'. replace (k =? id) with false by (symmetry; apply Nat.eqb_neq; exact Nk). unfold unread, hcount in *. rewrite Ws, (proj1 (proj2 (L k))).
      apply Mn. intros Ab'. apply N, A. left. exact Ab'.
    + exists E'. split; [reflexivity|]. split; [exact Kn|]. intros k N. assert (Nk : k <> id) by (intros ->; apply N, A; right; reflexivity).
      rewrite Pd'. replace (k =? id) with false by (symmetry; apply Nat.eqb_neq; exact Nk). unfold unread, hcount in *. rewrite Ws, (proj1 (proj2 (L k))).
      apply Mn. intros Ab'. apply N, A. left. exact Ab'.
Qed.

(** [r]'s decoder reports insertions. *)
Lemma case_notify n j d' : e = XDec r (Notify n) j -> decoder_step (i_dec i) (Notify n) d' -> o' = o -> i_dec i' = d' -> i_src i' = i_src i ->
  i_owe i' = i_owe i ++ [Increment n] -> i_dlane i' = i_dlane i -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee Dc Eo Ed Es Eo' Dl. rewrite Eo. destruct (dec_quiet _ _ Ee) as (L & Ws & Hf & Sf).
  assert (Si : sentF i' t = sentF i t) by (unfold sentF; rewrite Dl; reflexivity).
  assert (A : forall id, abandoned r id (t ++ [e]) <-> abandoned r id t) by (apply ab_other; intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc).
  pose proof s_li as LI.
  destruct (notify_inv _ _ _ Dc) as (P & Le & ->).
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  split; rewrite ?Sf, ?Si, ?Ed, ?Eo', ?Dl, ?Es; auto.
  - exact (decoder_preserved _ _ _ Sd Dc).
  - intros sid' D. rewrite (proj2 (proj2 (L sid'))). exact (Od _ D).
  - intros sid' D. rewrite (proj1 (L sid')). exact (Id _ D).
  - intros sid' S0. rewrite (proj1 (L sid')) in S0. exact (Id2 _ S0).
  - intros id H. apply A. apply Ca. rewrite app_assoc in H. apply in_app_or in H as [H|[Hc|[]]]; [exact H|discriminate Hc].
  - intros id H. unfold pend. rewrite Es. exact (Ab _ (proj1 (A id) H)).
  - intros id s1. rewrite Ws. exact (Sc id s1).
  - rewrite Hf, app_assoc, replies_app, Re. cbn [replies respond]. destruct (replies_least _ _ _ Re) as (_ & _ & Dy).
    replace ((0 <? n) && (known E' + n <=? inserted (dynamic E'))) with true.
    + eexists. split; [reflexivity|]. cbn [known reported]. split; [rewrite Kn; reflexivity|]. intros id N. cbn [outstanding]. unfold pend, unread, hcount in *. rewrite Es, Ws, (proj1 (proj2 (L id))).
      apply Mn. intros Ab'. apply N, A. exact Ab'.
    + symmetry. apply andb_true_iff. split; [apply Nat.ltb_lt; exact P|]. apply Nat.leb_le. rewrite Kn, Dy. unfold actual in Le. lia.
Qed.

(** [r] writes a unit of feedback it owes on its decoder stream. *)
Lemma case_sfeed sid txt f owe : e = XSay r sid txt (UFeed f) None -> i_dlane i = Some sid -> i_owe i = f :: owe -> o' = o ->
  i_dec i' = i_dec i -> i_src i' = i_src i -> i_owe i' = owe -> i_dlane i' = i_dlane i -> JInv (t ++ [e]) o' i'.
Proof.
  intros Ee D Ow Eo Ed Es Eo' Dl. rewrite Eo.
  assert (A : forall id, abandoned r id (t ++ [e]) <-> abandoned r id t) by (apply ab_other; intros ? ? ? Hc; rewrite Ee in Hc; discriminate Hc).
  pose proof (qw_say _ _ _ _ Ee) as Q. destruct (quiet_lanes _ _ t Q) as (L & _ & Sn).
  assert (Ws : forall id, wsecs p m w id (t ++ [e]) = wsecs p m w id t) by (intros id; rewrite wsecs_snoc, Sn; apply app_nil_r).
  assert (Sr : forall sid', said r sid' (t ++ [e]) = said r sid' t ++ if sid =? sid' then [(txt, UFeed f)] else []).
  { intros sid'. rewrite Ee, said_snoc_say, same_side_refl. reflexivity. }
  assert (Hr : forall sid', heard r sid' (t ++ [e]) = heard r sid' t) by (intros sid'; rewrite Ee, heard_app; cbn; apply app_nil_r).
  assert (Sf : sentF i' (t ++ [e]) = sentF i t ++ [f]) by (unfold sentF; rewrite Dl, D; cbn [dl_feed]; rewrite Sr, Nat.eqb_refl, feed_of_app; reflexivity).
  destruct s_pf as [z Pz].
  destruct J as [En Kp Pd Sd Od Id Id2 Ca Ab Sc (E' & Re & Kn & Mn)].
  split; rewrite ?Sf, ?Ed, ?Eo', ?Dl, ?Es; auto.
  - intros sid' D'. rewrite (proj2 (L sid')). exact (Od _ D').
  - intros sid' D'. rewrite Sr. apply starts_dec_app. exact (Id _ D').
  - intros sid' S0. rewrite Sr in S0. destruct (sid =? sid'); [exact (Id2 _ (starts_dec_snoc _ _ _ S0 eq_refl))|rewrite app_nil_r in S0; exact (Id2 _ S0)].
  - intros id H. apply A. apply Ca. rewrite Ow. rewrite <- app_assoc in H. exact H.
  - intros id H. unfold pend. rewrite Es. exact (Ab _ (proj1 (A id) H)).
  - intros id s1. rewrite Ws. exact (Sc id s1).
  - assert (Hf : heardF o (t ++ [e]) = heardF o t) by (unfold heardF; destruct (o_dlane o); cbn [dl_feed]; rewrite ?(proj2 (L _)); reflexivity).
    exists E'. rewrite Hf, skipn_app, <- app_assoc. replace (length (heardF o t) - length (sentF i t)) with 0 by (rewrite Pz, length_app; lia).
    cbn [skipn app]. rewrite <- Ow. split; [exact Re|]. split; [exact Kn|]. intros id N. unfold pend, unread, hcount. rewrite Es, Ws, Hr. apply Mn. intros Ab'. apply N, A. exact Ab'.
Qed.
End Step.

Lemma qr_read sid txt u : quiet w (XRead r sid txt u) = true.
Proof. cbn. change r with (opposite w). rewrite (proj2 (ss_opp w)). reflexivity. Qed.
Lemma qr_say sid txt u fs : quiet w (XSay r sid txt u fs) = true.
Proof. cbn. change r with (opposite w). rewrite (proj2 (ss_opp w)). reflexivity. Qed.
Lemma qr_dec op j : quiet w (XDec r op j) = true.
Proof. cbn. change r with (opposite w). rewrite (proj2 (ss_opp w)). reflexivity. Qed.
Lemma ostep_quiet o e o' : OStep p q w o e o' -> quiet w e = true -> o' = o.
Proof. intros S Q. destruct S; try reflexivity; cbn in Q; rewrite same_side_refl in Q; discriminate Q. Qed.
Lemma instr_inv d c d' : decoder_step d (Instruction c) d' -> exists t', apply_instruction (resident_table d) c = Some t' /\ d' = Decoder t' (reported d) (pending d) (allowance d).
Proof. intros H. inversion H; subst. eauto. Qed.
Lemma starts_dec_snoc2 l y : starts_dec (l ++ [y]) -> l <> [] -> starts_dec l.
Proof. intros (txt & ty & rest & E & D) N. destruct l as [|z l]; [contradiction|]. injection E as -> _. exists txt, ty, l. auto. Qed.
Lemma starts_dec_one x : starts_dec [x] -> exists txt ty, x = (txt, UType ty) /\ is_dec ty = true.
Proof. intros (txt & ty & rest & E & D). injection E as -> _. eauto. Qed.

Theorem jinv_step t e o o' i i' st : JInv t o i -> Out p q m b w t o -> In_ p2 q2 m b2 r t i -> OStep p q w o e o' -> IStep p2 q2 r t i e i' ->
  XRun (t ++ [e]) st -> Out p q m b w (t ++ [e]) o' -> In_ p2 q2 m b2 r (t ++ [e]) i' -> Back t -> Back (t ++ [e]) -> Final r (t ++ [e]) -> JInv (t ++ [e]) o' i'.
Proof.
  intros J O I OS IS X' O' I' Bk Bk' Fi. pose proof (j_sound _ _ _ J) as Sd.
  inversion IS as [sid txt ty R Ee|sid txt c d' L R Dc|sid txt blk s d' K R P Dc|sid txt f Nh R|sid txt f R|s fs f j rest d' T Dc|id f j d' Dc|n j d' Dc
    |sid txt ty R Ee|sid txt f owe L R Ow|sid txt u fs N1 N2|e0 Q]; subst.
  - pose proof (ostep_quiet _ _ _ OS (qr_read _ _ _)) as ->.
    eapply case_rread; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_read _ _ _)) as ->. pose proof (decoder_preserved _ _ _ Sd Dc) as Sd'.
    destruct (instr_inv _ _ _ Dc) as (t' & Ap & Ed). eapply case_rread; eauto; try reflexivity; cbn [i_dec]; rewrite Ed; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_read _ _ _)) as ->. eapply case_rhead; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_read _ _ _)) as ->. eapply case_rread; eauto; try reflexivity. destruct f; try reflexivity; discriminate Nh.
  - pose proof (ostep_quiet _ _ _ OS (qr_read _ _ _)) as ->. eapply case_rread; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_dec _ _)) as ->. eapply case_deliver; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_dec _ _)) as ->. eapply case_abandon; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_dec _ _)) as ->. eapply case_notify; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_say _ _ _ _)) as ->.
    assert (Sr : forall sid', said r sid' (t ++ [XSay r sid txt (UType ty) None]) = said r sid' t ++ if sid =? sid' then [(txt, UType ty)] else []).
    { intros sid'. rewrite said_snoc_say, same_side_refl. reflexivity. }
    assert (Z : said r sid t = []).
    { destruct (Bk' sid) as (_ & (pp & U) & _). rewrite Sr, Nat.eqb_refl in U. exact (type_first _ _ _ _ _ U). }
    eapply case_rsay; eauto; try reflexivity.
    + intros Id sid' D'. cbn [i_dlane] in D'. rewrite Sr. destruct (is_dec ty) eqn:Dt.
      * injection D' as <-. rewrite Nat.eqb_refl, Z. exists txt, ty, []. auto.
      * apply starts_dec_app. exact (Id _ D').
    + intros Id2 sid' S. cbn [i_dlane]. rewrite Sr in S. destruct (Nat.eq_dec sid sid') as [<-|Nq].
      * rewrite Nat.eqb_refl, Z in S. cbn in S. destruct (starts_dec_one _ S) as (x & y & Ex & Dy). injection Ex as _ <-. rewrite Dy. reflexivity.
      * rewrite (proj2 (Nat.eqb_neq _ _) Nq), app_nil_r in S. pose proof (Id2 _ S) as Ds. destruct (is_dec ty) eqn:Dt; [rewrite (Ee eq_refl) in Ds; discriminate Ds|exact Ds].
    + unfold sentF. cbn [i_dlane]. destruct (is_dec ty) eqn:Dt.
      * rewrite (Ee eq_refl). cbn [dl_feed]. rewrite Sr, Nat.eqb_refl, Z. reflexivity.
      * destruct (i_dlane i) as [k|]; cbn [dl_feed]; [|reflexivity]. rewrite Sr, feed_of_app. destruct (sid =? k); cbn; rewrite ?app_nil_r; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_say _ _ _ _)) as ->. eapply case_sfeed; eauto; reflexivity.
  - pose proof (ostep_quiet _ _ _ OS (qr_say _ _ _ _)) as ->.
    assert (Sr : forall sid', said r sid' (t ++ [XSay r sid txt u fs]) = said r sid' t ++ if sid =? sid' then [(txt, u)] else []).
    { intros sid'. rewrite said_snoc_say, same_side_refl. reflexivity. }
    eapply case_rsay; eauto; try reflexivity.
    + intros Id sid' D'. rewrite Sr. apply starts_dec_app. exact (Id _ D').
    + intros Id2 sid' S. rewrite Sr in S. destruct (sid =? sid'); [exact (Id2 _ (starts_dec_snoc _ _ _ S N1))|rewrite app_nil_r in S; exact (Id2 _ S)].
    + unfold sentF. match goal with |- dl_feed (i_dlane ?x) _ = _ => destruct (i_dlane x) as [k|] end; cbn [dl_feed]; [|reflexivity]. rewrite Sr, feed_of_app. destruct (sid =? k); cbn; rewrite ?app_nil_r; [|reflexivity].
      destruct u; try discriminate N2; cbn; rewrite ?app_nil_r; reflexivity.
  - idtac.
    inversion OS as [sid txt ty R E|sid txt c e' L R U|sid txt blk s fs e' K R P Em|sid txt f Nh R|sid txt f R|sid txt ty R E|sid txt f e' L R Rs|sid txt u N1 N2|op j|e1 Q']; subst.
    + eapply frame_w; eauto; reflexivity.
    + eapply case_ins; eauto; reflexivity.
    + eapply case_head; eauto; reflexivity.
    + eapply frame_w; eauto; try reflexivity. intros id cs. destruct f; try reflexivity; discriminate Nh.
    + eapply frame_w; eauto; reflexivity.
    + destruct (is_dec ty) eqn:Dt.
      * eapply case_dtype; eauto; reflexivity.
      * eapply frame_w; eauto; try reflexivity. intros sid'. cbn. destruct (same_side w w && (sid =? sid')); reflexivity.
    + eapply case_rfeed; eauto; reflexivity.
    + eapply frame_w; eauto; try reflexivity. intros sid'. cbn. destruct (same_side w w && (sid =? sid')); cbn; [|reflexivity]. destruct u; try discriminate N2; reflexivity.
    + eapply frame_w; eauto; reflexivity.
    + eapply frame_w; eauto; try reflexivity.
      * intros sid'. rewrite heard_quiet by exact Q'. reflexivity.
      * intros id cs. exact (proj2 (proj2 (quiet_lanes _ _ t Q')) id cs).
Qed.

Lemma final_prefix t u : Final r (t ++ u) -> Final r t.
Proof.
  intros F t1 t2 id f j txt blk E Y. apply (F t1 (t2 ++ u) id f j txt blk); [rewrite E, <- app_assoc; reflexivity|apply in_or_app; left; exact Y].
Qed.

Lemma jinv_start : JInv [] (out0 m b) (in0 m b2).
Proof.
  constructor.
  - exact (encoder_invariant m b _ (HFQpackState.init _ _)).
  - cbn. lia.
  - reflexivity.
  - exact (decoder_invariant m b2 _ (ready _ _)).
  - intros sid D. discriminate D.
  - intros sid D. discriminate D.
  - intros sid (txt & ty & rest & E & _). discriminate E.
  - intros id [].
  - intros id _. reflexivity.
  - intros id s0 [].
  - exists (fresh m b). split; [reflexivity|]. split; [reflexivity|]. intros id _. reflexivity.
Qed.

(** At every moment of a run of the two parts. *)
Theorem jinv_run t : forall st o i, XRun t st -> Out p q m b w t o -> In_ p2 q2 m b2 r t i -> (forall t1 t2, t = t1 ++ t2 -> Back t1) -> Final r t -> JInv t o i.
Proof.
  induction t as [|e t IH] using rev_ind; intros st o' i' X O I B F.
  - assert (Hn : forall (A : Type) (a : list A) x, [] = a ++ [x] -> False) by (intros A a x E; destruct a; discriminate).
    inversion O; try (exfalso; match goal with E : _ ++ [_] = [] |- _ => apply (f_equal (@length _)) in E; rewrite ?length_app in E; cbn in E; lia end).
    inversion I; try (exfalso; match goal with E : _ ++ [_] = [] |- _ => apply (f_equal (@length _)) in E; rewrite ?length_app in E; cbn in E; lia end). exact jinv_start.
  - destruct (out_snoc _ _ _ _ _ _ _ _ O) as (o & O0 & OS). destruct (in_snoc _ _ _ _ _ _ _ _ I) as (i & I0 & IS).
    destruct (xrun_prefix _ _ _ X) as [s0 X0].
    assert (J : JInv t o i) by (apply (IH s0 o i X0 O0 I0); [intros t1 t2 E; apply (B t1 (t2 ++ [e])); rewrite E, <- app_assoc; reflexivity|exact (final_prefix _ _ F)]).
    apply (jinv_step t e o o' i i' st J O0 I0 OS IS X O I); [apply (B t [e]); reflexivity|apply (B (t ++ [e]) []); rewrite app_nil_r; reflexivity|exact F].
Qed.

(** ** The count window *)
Theorem count_window t st o i : XRun t st -> Out p q m b w t o -> In_ p2 q2 m b2 r t i -> (forall t1 t2, t = t1 ++ t2 -> Back t1) -> Final r t -> CountWindow m w t.
Proof.
  intros X O I B F t1 t2 sid txt blk u1 u2 txt' fs e0 rest r0 Et Eu Lu Ne Re.
  assert (E1 : t = (t1 ++ [XRead r sid txt (UFrame (FHeaders blk))]) ++ t2) by (rewrite Et, <- app_assoc; reflexivity).
  rewrite E1 in X, O, I. destruct (xrun_prefix _ _ _ X) as [s1 X1]. destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o1' O1]. destruct (in_prefix _ _ _ _ _ _ _ _ I) as [i1' I1].
  destruct (out_snoc _ _ _ _ _ _ _ _ O1) as (o1 & O0 & OS). destruct (in_snoc _ _ _ _ _ _ _ _ I1) as (i1 & I0 & IS). destruct (xrun_prefix _ _ _ X1) as [s0 X0].
  assert (B1 : forall a c, t1 ++ [XRead r sid txt (UFrame (FHeaders blk))] = a ++ c -> Back a) by (intros a c E; apply (B a (c ++ t2)); rewrite E1, E, <- app_assoc; reflexivity).
  assert (F1 : Final r (t1 ++ [XRead r sid txt (UFrame (FHeaders blk))])) by (rewrite E1 in F; exact (final_prefix _ _ F)).
  assert (J : JInv t1 o1 i1).
  { apply (jinv_run t1 s0 o1 i1 X0 O0 I0); [intros a c E; apply (B1 a (c ++ [XRead r sid txt (UFrame (FHeaders blk))])); rewrite E, <- app_assoc; reflexivity|exact (final_prefix _ _ F1)]. }
  destruct (read_window t1 _ o1 o1' i1 i1' s1 J O0 I0 X1 O1 I1 F1 sid txt blk eq_refl)
    as (v1 & v2 & fs' & tb & sw & Ev & Lv & Bt & Pt & _ & _ & Wd).
  assert (Euv : u1 = v1).
  { apply (say_pos_unique w sid t u1 txt' (UFrame (FHeaders blk)) fs u2 v1 txt (UFrame (FHeaders blk)) fs' (v2 ++ XRead r sid txt (UFrame (FHeaders blk)) :: t2) Eu).
    - rewrite Et, Ev, <- app_assoc. reflexivity.
    - rewrite Lu, Lv. reflexivity. }
  subst v1. destruct (parse_ric _ _ _ _ _ Pt) as (e1 & r1 & N1 & R1). rewrite Ne in N1. injection N1 as <- _.
  rewrite (built_maximum _ _ _ Bt), (built_count _ _ _ Bt) in R1. cbn [maximum start] in R1. rewrite Re in R1. injection R1 as ->.
  destruct (in_inv _ _ _ _ _ _ _ I0) as [Bi _ _ _]. rewrite (built_count _ _ _ Bi) in Wd. exact Wd.
Qed.
End Joint.

(** ** Both directions played by the two ends *)
(** The units [w] reads of the other end's lanes are the first ones it
    wrote, when the other end plays its writing part and [w] its reading
    part in the other direction. *)
Lemma back_of p q m1 b1 w p2 q2 m2 b2 t st o i : XRun t st -> Out p q m1 b1 (opposite w) t o -> In_ p2 q2 m2 b2 w t i -> forall t1 t2, t = t1 ++ t2 -> Back w t1.
Proof.
  intros X O I t1 t2 E. subst t. destruct (xrun_prefix _ _ _ X) as [s1 X1]. destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o1 O1]. destruct (in_prefix _ _ _ _ _ _ _ _ I) as [i1 I1].
  intros sid. split; [exists p2; exact (proj1 (in_units _ _ _ _ _ _ _ I1 sid))|]. split; [exists p; exact (proj1 (out_units _ _ _ _ _ _ _ O1 sid))|].
  rewrite <- (opposite_twice w) in I1. pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ X1 O1 I1 sid) as U. rewrite opposite_twice in U. exact U.
Qed.

(** The target statement of HFX68: each end conforms in both of its
    parts, the reader keeps abandoned streams abandoned, and the two use
    the same largest capacity in this direction.  Then every field section
    the reader decodes has the fields the writer meant. *)
Theorem consistent_independent t st w p q m b o p2 q2 b2 i : XRun t st -> Out p q m b w t o -> In_ p2 q2 m b2 (opposite w) t i ->
  SenderConforms (opposite w) t -> ReceiverConforms w t -> Final (opposite w) t -> Consistent3 w t.
Proof.
  intros X O I (p' & q' & m' & b' & o' & O') (p'' & q'' & m'' & b'' & i'' & I'') F.
  apply (consistent3 t st w p q m b o p2 q2 b2 i X O I).
  exact (count_window p q m b w p2 q2 b2 t st o i X O I (back_of _ _ _ _ _ _ _ _ _ _ _ _ _ X O' I'') F).
Qed.
