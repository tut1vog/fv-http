(** * HF-X-IV, HFX38 (file HXRefH2): the two HTTP/2 programs of REF, as an
      execution of the connection

    [RefH2Pair.closed] runs REF's HTTP/2 client and its origin server on
    one connection, with every cut of the octets.  Each of its runs has a
    history of [HFXH2Wire]: the frames that either program says, what is
    written, what arrives, and each frame that is read.  Nothing of REF is
    changed, and nothing is asked of a run ([closed_wire]).

        Out w     octets written                        [WWrite]
        Inn y     octets arrive, then all frames that   [WArrive], [WRead]s,
                  are whole are read and the next said  [WSay]s
        End       the connection is found ended         [WStop] of the other and [WEnd] clean,
                                                        when it had finished; else [WEnd] lost
        Show      nothing on the connection *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Notes RefH2Way RefH2Duo RefH2Pair RefH2Closed HFXH2Unit HFXH2Wire HFXH2Msg.
From FvHttp Require HFH2Envelope RefH2 HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

Local Abbreviation bk w := (streams_of w).
(** ** One frame *)
Definition pn who (x : note) : piece := HFXH2Wire.Piece (top_of (put who x)) (load_of (put who x)) (octets_of (put who x)).
Definition said_bye (l n : Z) : notice := match parse_notice (put32 l ++ put32 n) with Some g => g | None => Notice 0 0 [] end.
(** What it makes of the table, and what it says to the streams. *)
Definition mean1 (c : HFHpack.context) (x : note) : option (HFHpack.context * option (nat * item)) :=
  match x with
  | Got => Some (HFHpack.acknowledge c 4096, None)
  | Top i fin pl => match HFHpack.decode lim c pl with Some (c', fs) => Some (c', Some (i, Msg (Fields (HFH2Frames.Headers fin) fs))) | None => None end
  | Bulk i fin d => Some (c, Some (i, Msg (Payload fin d (length d))))
  | RefH2Notes.Bye l n => Some (c, Some (0, HFXH2Unit.Bye (said_bye l n)))
  | _ => Some (c, None) end.
Lemma mean_is who x c : fine x -> understand lim (pn who x) (Some 4096%N) (c, None) = option_map (fun r => ((fst r, None), snd r)) (mean1 c x).
Proof.
  intros F. unfold understand, pn. cbn [pc_head pc_load]. destruct x as [| |i n|i fin pl|i fin d|l n].
  - destruct who; reflexivity.
  - reflexivity.
  - cbn. reflexivity.
  - destruct F as [[F0 _] _]. destruct i as [|i]; [lia|]. cbn [put top_of load_of snd].
    replace (HFH2Envelope.to_block true (head_of 1 (if fin then 5 else 4) (Z.of_nat (S i)) pl) pl) with (@inr HFH2StateErrors.fault HFH2Frames.frame (First (S i) (HFH2Frames.Headers fin) true pl)) by (unfold HFH2Envelope.to_block, head_of; cbn [HFH2Envelope.kind HFH2Envelope.sid]; rewrite Nat2Z.id; destruct fin; reflexivity).
    cbn [HFH2Frames.step block fst snd mean1]. destruct (HFHpack.decode lim c pl) as [[c' fs]|]; [|reflexivity]. destruct fin; reflexivity.
  - destruct F as [[F0 _] _]. destruct i as [|i]; [lia|]. cbn [put top_of load_of snd].
    replace (HFH2Envelope.to_block true (head_of 0 (if fin then 1 else 0) (Z.of_nat (S i)) d) d) with (@inr HFH2StateErrors.fault HFH2Frames.frame (HFH2Frames.Data (S i) fin false d)) by (unfold HFH2Envelope.to_block, head_of; cbn [HFH2Envelope.kind HFH2Envelope.sid]; rewrite Nat2Z.id; destruct fin; reflexivity).
    cbn [HFH2Frames.step unpad fst snd mean1 item_of option_map]. destruct fin; reflexivity.
  - cbn [put top_of load_of snd]. unfold HFH2Envelope.to_block, head_of. cbn [HFH2Envelope.kind HFH2Envelope.sid HFH2Frames.step fst snd mean1 item_of]. reflexivity.
Qed.
Fixpoint means (c : HFHpack.context) (xs : list note) : option (HFHpack.context * list (nat * item)) :=
  match xs with
  | [] => Some (c, [])
  | x :: l => match mean1 c x with Some (c', y) => option_map (fun r => (fst r, match y with Some z => z :: snd r | None => snd r end)) (means c' l) | None => None end end.
Lemma means_snoc xs : forall c c1 l x c2 y, means c xs = Some (c1, l) -> mean1 c1 x = Some (c2, y) -> means c (xs ++ [x]) = Some (c2, l ++ match y with Some z => [z] | None => [] end).
Proof.
  induction xs as [|z xs IH]; intros c c1 l x c2 y M N; cbn [means app] in *; [injection M as <- <-; rewrite N; cbn; destruct y; reflexivity|].
  destruct (mean1 c z) as [[c' w]|]; [|discriminate M]. destruct (means c' xs) as [[c3 l3]|] eqn:E; [|discriminate M]. cbn in M. injection M as -> <-. rewrite (IH _ _ _ _ _ _ E N). cbn. destruct w; reflexivity.
Qed.

(** ** The book of one end *)
Record Books (u : ust) who (w : watch) : Prop := {
  bo_seen : seen (p_book (u_end u who)) = seen (bk w);
  bo_view : forall j, view (p_book (u_end u who)) j = view (bk w) j;
  bo_bye : p_bye (u_end u who) = received (w_snap w) }.
Lemma write_same b b' i t : seen b = seen b' -> (forall j, view b j = view b' j) -> seen (write b i t) = seen (write b' i t) /\ forall j, view (write b i t) j = view (write b' i t) j.
Proof. intros A B. unfold write. cbn [seen view]. rewrite A, (B i). split; [reflexivity|]. intros j. rewrite (B j). reflexivity. Qed.
Lemma book_move_ok who d i op b n : book_move who d i op b = Some n -> exists t, advance who (view b i) d op = Some t /\ identifier who d b i t /\ n = write b i t.
Proof.
  unfold book_move. destruct (advance _ _ _ _) as [t|]; [|discriminate]. destruct (_ && _) eqn:C; [|discriminate]. intros [= <-]. exists t. split; [reflexivity|]. split; [|reflexivity].
  apply andb_true_iff in C as [R C]. apply andb_true_iff in R as [R0 R1]. apply Z.ltb_lt in R0. apply Z.leb_le in R1. split; [split; assumption|]. intros L. rewrite L in C. cbn [negb orb] in C. apply andb_true_iff in C as [O F]. apply same_end_eq in O.
  split; [split; [split; assumption|exact O]|]. intros j J Oj. rewrite forallb_forall in F. specialize (F j J). rewrite (proj2 (same_end_eq _ _) Oj) in F. apply Nat.ltb_lt. exact F.
Qed.
Lemma identifier_same who d b b' i t : seen b = seen b' -> view b i = view b' i -> identifier who d b' i t -> identifier who d b i t.
Proof. unfold identifier. intros -> ->. auto. Qed.

(** What the audit has checked of a note that touches the streams. *)
Lemma audit_msg who app d by_ x w w' i op : observe who app d (top_of (put by_ x)) (load_of (put by_ x)) w = Some w' -> fine x -> w_part_in w = None -> w_part_out w = None ->
  (exists fin pl, x = Top i fin pl /\ op = Headers fin) \/ (exists fin b, x = Bulk i fin b /\ op = Data fin) ->
  (d = Local -> view (bk w) i = Idle -> received (w_snap w) = None) /\ exists t, advance who (view (bk w) i) d op = Some t /\ identifier who d (bk w) i t /\ bk w' = write (bk w) i t /\ received (w_snap w') = received (w_snap w).
Proof.
  intros O Fx Pi Po K. apply observed in O as [_ (f & c & it & os & B & St & _ & Se & _ & G & _) _ _ _].
  assert (It : exists e, it = Some (i, e) /\ message_op e = Some op /\ os = [Frame d i e]).
  { destruct K as [(fin & pl & -> & ->)|(fin & b & -> & ->)]; destruct Fx as [[F0 _] _]; destruct i as [|i]; try lia; cbn [put top_of load_of snd] in *.
    - replace (HFH2Envelope.to_block true (head_of 1 (if fin then 5 else 4) (Z.of_nat (S i)) pl) pl) with (@inr HFH2StateErrors.fault HFH2Frames.frame (First (S i) (HFH2Frames.Headers fin) true pl)) in B by (unfold HFH2Envelope.to_block, head_of; cbn [HFH2Envelope.kind HFH2Envelope.sid]; rewrite Nat2Z.id; destruct fin; reflexivity).
      injection B as <-. assert (Q : match d with Local => w_part_out w | Remote => w_part_in w end = None) by (destruct d; assumption). rewrite Q in St. cbn [HFH2Frames.step block] in St. destruct (HFHpack.decode _ _ _) as [[c1 fs]|]; [|discriminate St]. injection St as _ _ <-. cbn in Se. injection Se as <-. eauto.
    - replace (HFH2Envelope.to_block true (head_of 0 (if fin then 1 else 0) (Z.of_nat (S i)) b) b) with (@inr HFH2StateErrors.fault HFH2Frames.frame (HFH2Frames.Data (S i) fin false b)) in B by (unfold HFH2Envelope.to_block, head_of; cbn [HFH2Envelope.kind HFH2Envelope.sid]; rewrite Nat2Z.id; destruct fin; reflexivity).
      injection B as <-. assert (Q : match d with Local => w_part_out w | Remote => w_part_in w end = None) by (destruct d; assumption). rewrite Q in St. cbn in St. injection St as _ _ <-. cbn in Se. injection Se as <-. eauto. }
  destruct It as (e & -> & Mo & ->). cbn [goes go] in G. rewrite Mo in G. destruct (negb (remote d) && _ && _) eqn:N; [discriminate G|]. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate G]. cbn in G. injection G as G.
  destruct (book_move_ok _ _ _ _ _ _ M) as (t & A & I & ->). split.
  - intros -> V. unfold idle in N. unfold streams_of in V. rewrite V in N. cbn in N. destruct (received _); [discriminate N|reflexivity].
  - exists t. unfold streams_of. rewrite <- G. auto.
Qed.
Lemma audit_bye who app w w' l n by_ : observe who app Remote (top_of (put by_ (RefH2Notes.Bye l n))) (load_of (put by_ (RefH2Notes.Bye l n))) w = Some w' -> w_part_in w = None ->
  (0 <= last (said_bye l n) <= limit_of (received (w_snap w)))%Z /\ received (w_snap w') = Some (said_bye l n).
Proof.
  intros O Pi. apply observed in O as [_ (f & c & it & os & B & S & _ & Se & _ & G & _) _ _ _]. cbn [put top_of load_of snd] in *. injection B as <-. rewrite Pi in S. cbn in S. injection S as _ _ <-. unfold said_bye. cbn in Se.
  destruct (parse_notice (put32 l ++ put32 n)) as [g|] eqn:P; [|discriminate P]. cbn in P. injection P as <-. injection Se as <-. cbn [goes go] in G. destruct (_ && _ && _) eqn:K; [|discriminate G]. apply andb_true_iff in K as [K _]. apply andb_true_iff in K as [K1 K2]. injection G as <-. apply Z.leb_le in K1, K2. split; [split; assumption|reflexivity].
Qed.

(** ** What one frame does *)
Lemma at_other {A : Type} (f : endpoint -> A) who x : at_end f who x (other who) = f (other who).
Proof. apply at_there. exact (proj1 (other_not who)). Qed.
(** Of a frame that touches no stream, the book stays. *)
Definition Still (x : note) w w' := match x with
  | Top _ _ _ | Bulk _ _ _ => True
  | RefH2Notes.Bye _ _ => (forall j, view (bk w') j = view (bk w) j) /\ seen (bk w') = seen (bk w)
  | _ => ((forall j, view (bk w') j = view (bk w) j) /\ seen (bk w') = seen (bk w)) /\ received (w_snap w') = received (w_snap w) end.
Lemma effect_still who d x w w' : effect who d x w w' -> Still x w w'.
Proof. intros E. pose proof (ef_book _ _ _ _ _ E) as B. pose proof (ef_received _ _ _ _ _ E) as R. destruct x; cbn; auto; (split; [exact B|apply R; discriminate]). Qed.
Lemma say_unit u who app x w w' y : Books u who w -> p_says (u_end u who) = true -> observe who app Local (top_of (put who x)) (load_of (put who x)) w = Some w' -> Still x w w' -> fine x -> w_part_in w = None -> w_part_out w = None ->
  mean1 (RefH2Watch.w_out w) x = Some (RefH2Watch.w_out w', y) ->
  exists u', Says u who y u' /\ Books u' who w' /\ u_end u' (other who) = u_end u (other who) /\ u_read u' = u_read u /\ u_said u' (other who) = u_said u (other who) /\ u_said u' who = u_said u who ++ match y with Some z => [z] | None => [] end /\
    p_says (u_end u' who) = p_says (u_end u who) /\ p_hears (u_end u' who) = p_hears (u_end u who) /\ p_rst (u_end u' who) = p_rst (u_end u who).
Proof.
  intros [Bs Bv Bb] P O E F Pi Po M.
  assert (Non : y = None -> ((forall j, view (bk w') j = view (bk w) j) /\ seen (bk w') = seen (bk w)) /\ received (w_snap w') = received (w_snap w) -> exists u', Says u who y u' /\ Books u' who w' /\ u_end u' (other who) = u_end u (other who) /\ u_read u' = u_read u /\ u_said u' (other who) = u_said u (other who) /\ u_said u' who = u_said u who ++ match y with Some z => [z] | None => [] end /\
    p_says (u_end u' who) = p_says (u_end u who) /\ p_hears (u_end u' who) = p_hears (u_end u who) /\ p_rst (u_end u' who) = p_rst (u_end u who)).
  { intros -> [[V S] R]. exists u. split; [split; auto|]. split; [constructor; [congruence|intros j; rewrite V; auto|rewrite R; exact Bb]|]. rewrite app_nil_r. auto 10. }
  assert (Msg_ : forall i op z, y = Some (i, Msg z) -> op_of (Msg z) = Some op -> ((exists fin pl, x = Top i fin pl /\ op = Headers fin) \/ (exists fin b, x = Bulk i fin b /\ op = Data fin)) -> exists u', Says u who y u' /\ Books u' who w' /\ u_end u' (other who) = u_end u (other who) /\ u_read u' = u_read u /\ u_said u' (other who) = u_said u (other who) /\ u_said u' who = u_said u who ++ match y with Some z => [z] | None => [] end /\
    p_says (u_end u' who) = p_says (u_end u who) /\ p_hears (u_end u' who) = p_hears (u_end u who) /\ p_rst (u_end u' who) = p_rst (u_end u who)).
  { intros i op z -> Oz K. destruct (audit_msg _ _ _ _ _ _ _ _ _ O F Pi Po K) as (Op & t & A & I & Ew & Er). eexists. split.
    - split; [exact P|]. eapply (US_say u who i (Msg z) t); [exact P|exists op; split; [exact Oz|]; split; [rewrite Bv; exact A|exact (identifier_same _ _ _ _ _ _ Bs (Bv i) I)]|]. intros V. unfold open_allowed. rewrite Bb. apply (Op eq_refl). rewrite <- Bv. exact V.
    - cbn [say_ u_end u_read u_said]. unfold now_. rewrite !at_here, !at_other. cbn [moved p_book p_bye p_says p_hears p_rst]. split; [|auto 10]. destruct (write_same _ _ i t Bs Bv) as [W1 W2]. constructor; cbn [say_ u_end]; unfold now_; rewrite ?at_here; cbn [moved p_book p_bye]; [rewrite Ew; exact W1|intros j; rewrite Ew; apply W2|congruence]. }
  rename E into Bk. destruct x as [| |i n|i fin pl|i fin d|l n]; cbn [mean1] in M.
  1-3: injection M as _ <-; apply Non; [reflexivity|exact Bk].
  - destruct (HFHpack.decode _ _ _) as [[c fs]|]; [|discriminate M]. injection M as _ <-. eapply Msg_; [reflexivity|reflexivity|left; eauto].
  - injection M as _ <-. eapply Msg_; [reflexivity|reflexivity|right; eauto].
  - injection M as _ <-. eexists. split; [split; [exact P|]; apply US_bye; exact P|]. cbn [say_ u_end u_read u_said]. unfold now_. rewrite !at_here, !at_other. split; [|auto 10]. destruct Bk as [V S].
    assert (Er : received (w_snap w') = received (w_snap w)).
    { apply observed in O as [_ (f & c & it & os & B & St & _ & Se & _ & G & _) _ _ _]. cbn [put top_of load_of snd] in *. injection B as <-. rewrite Po in St. cbn in St. injection St as _ _ <-. cbn in Se. match type of Se with (if ?b then _ else _) = _ => destruct b end; [|discriminate Se]. injection Se as <-. cbn in G. injection G as <-. reflexivity. }
    constructor; cbn [say_ u_end]; unfold now_; rewrite ?at_here; [congruence|intros j; rewrite V; apply Bv|congruence].
Qed.
Lemma hear_unit u who app x w w' y : Books u who w -> p_hears (u_end u who) = true -> observe who app Remote (top_of (put (other who) x)) (load_of (put (other who) x)) w = Some w' -> Still x w w' -> fine x -> w_part_in w = None -> w_part_out w = None ->
  mean1 (RefH2Watch.w_in w) x = Some (RefH2Watch.w_in w', y) -> match y with Some z => nth_error (u_said u (other who)) (u_read u who) = Some z | None => True end ->
  exists u', Hears u who y true u' /\ Books u' who w' /\ u_end u' (other who) = u_end u (other who) /\ u_said u' = u_said u /\ u_read u' (other who) = u_read u (other who) /\ u_read u' who = u_read u who + match y with Some _ => 1 | None => 0 end /\
    p_says (u_end u' who) = p_says (u_end u who) /\ p_hears (u_end u' who) = p_hears (u_end u who) /\ p_rst (u_end u' who) = p_rst (u_end u who).
Proof.
  intros [Bs Bv Bb] P O E F Pi Po M Nx.
  assert (Non : y = None -> ((forall j, view (bk w') j = view (bk w) j) /\ seen (bk w') = seen (bk w)) /\ received (w_snap w') = received (w_snap w) -> exists u', Hears u who y true u' /\ Books u' who w' /\ u_end u' (other who) = u_end u (other who) /\ u_said u' = u_said u /\ u_read u' (other who) = u_read u (other who) /\ u_read u' who = u_read u who + match y with Some _ => 1 | None => 0 end /\
    p_says (u_end u' who) = p_says (u_end u who) /\ p_hears (u_end u' who) = p_hears (u_end u who) /\ p_rst (u_end u' who) = p_rst (u_end u who)).
  { intros -> [[V S] R]. exists u. split; [split; auto|]. split; [constructor; [congruence|intros j; rewrite V; auto|rewrite R; exact Bb]|]. rewrite Nat.add_0_r. auto 10. }
  assert (Msg_ : forall i op z, y = Some (i, Msg z) -> op_of (Msg z) = Some op -> ((exists fin pl, x = Top i fin pl /\ op = Headers fin) \/ (exists fin b, x = Bulk i fin b /\ op = Data fin)) -> exists u', Hears u who y true u' /\ Books u' who w' /\ u_end u' (other who) = u_end u (other who) /\ u_said u' = u_said u /\ u_read u' (other who) = u_read u (other who) /\ u_read u' who = u_read u who + match y with Some _ => 1 | None => 0 end /\
    p_says (u_end u' who) = p_says (u_end u who) /\ p_hears (u_end u' who) = p_hears (u_end u who) /\ p_rst (u_end u' who) = p_rst (u_end u who)).
  { intros i op z -> Oz K. destruct (audit_msg _ _ _ _ _ _ _ _ _ O F Pi Po K) as (_ & t & A & I & Ew & Er). eexists. split.
    - split; [exact P|]. eapply (US_read u who i (Msg z) t); [exact P|exact Nx|exists op; split; [exact Oz|]; split; [rewrite Bv; exact A|exact (identifier_same _ _ _ _ _ _ Bs (Bv i) I)]].
    - cbn [read_ u_end u_read u_said]. unfold now_. rewrite !at_here, !at_other. cbn [moved p_book p_bye p_says p_hears p_rst]. rewrite Nat.add_1_r. split; [|auto 10]. destruct (write_same _ _ i t Bs Bv) as [W1 W2]. constructor; cbn [read_ u_end]; unfold now_; rewrite ?at_here; cbn [moved p_book p_bye]; [rewrite Ew; exact W1|intros j; rewrite Ew; apply W2|congruence]. }
  rename E into Bk. destruct x as [| |i n|i fin pl|i fin d|l n]; cbn [mean1] in M.
  1-3: injection M as _ <-; apply Non; [reflexivity|exact Bk].
  - destruct (HFHpack.decode _ _ _) as [[c fs]|]; [|discriminate M]. injection M as _ <-. eapply Msg_; [reflexivity|reflexivity|left; eauto].
  - injection M as _ <-. eapply Msg_; [reflexivity|reflexivity|right; eauto].
  - injection M as _ <-. destruct (audit_bye _ _ _ _ _ _ _ O Pi) as [Lm Er]. eexists. split; [split; [exact P|]; apply US_told; [exact P|exact Nx|rewrite Bb; exact Lm]|]. cbn [read_ u_end u_read u_said]. unfold now_. rewrite !at_here, !at_other, Nat.add_1_r. cbn [noted p_book p_bye p_says p_hears p_rst]. split; [|auto 10]. destruct Bk as [V S].
    constructor; cbn [read_ u_end]; unfold now_; rewrite ?at_here; cbn [noted p_book p_bye]; [congruence|intros j; rewrite V; apply Bv|congruence].
Qed.

(** ** The connection, as the two programs have it *)
Definition one_ (y : option (nat * item)) := match y with Some z => [z] | None => [] end.
Definition kept_ev (e : wev) := match e with WSay _ _ _ k _ => k = Some 4096%N | WRead _ _ _ k _ kept => k = Some 4096%N /\ kept = true | _ => True end.
(** More of the execution, in which all that is read is kept, and the
    tables are tuned to the 4096 octets of either end's settings. *)
Definition Mo st h st' := WMore lim 16384 st h st' /\ Forall kept_ev h.
Lemma mo_none st : Mo st [] st. Proof. split; constructor. Qed.
Lemma mo_one st e st' : WStep lim 16384 st e st' -> kept_ev e -> Mo st [e] st'.
Proof. intros S K. split; [exact (WM_step _ _ _ [] _ _ _ (WM_here _ _ _) S)|auto]. Qed.
Record Seat (st : wst) who (k : link) (N No : list note) : Prop := {
  se_books : Books (w_u st) who (k_watch k);
  se_parts : w_part_in (k_watch k) = None /\ w_part_out (k_watch k) = None;
  se_fine : Forall fine N;
  se_txt : w_txt st who = map (pn who) N;
  se_said : k_said k = whole_ who (w_txt st who);
  se_put : w_put st who + length (k_left k) = length (k_said k);
  se_come : w_come st (other who) = length (k_heard k);
  se_out : HFXH2Wire.w_out st who = (RefH2Watch.w_out (k_watch k), None);
  se_in : HFXH2Wire.w_in st who = (RefH2Watch.w_in (k_watch k), None);
  se_means : means HFHpack.initial N = Some (RefH2Watch.w_out (k_watch k), u_said (w_u st) who);
  se_local : half Local (w_seen (k_watch k)) = msgs (u_said (w_u st) who);
  se_got : w_got st who <= length No;
  se_reads : exists l, means HFHpack.initial (firstn (w_got st who) No) = Some (RefH2Watch.w_in (k_watch k), l) /\ length l = u_read (w_u st) who /\ half Remote (w_seen (k_watch k)) = msgs l;
  se_heard : if k_magic k then who = Server /\ w_got st who = 0 /\ k_heard k = k_rest k else k_heard k = whole_ (other who) (map (pn (other who)) (firstn (w_got st who) No)) ++ k_rest k }.
Definition Flags (st st' : wst) := (forall e, p_says (u_end (w_u st') e) = p_says (u_end (w_u st) e) /\ p_hears (u_end (w_u st') e) = p_hears (u_end (w_u st) e)) /\ forall e, w_net st' e = w_net st e.
Lemma both_ends (P : endpoint -> Prop) who : P who -> P (other who) -> forall e, P e.
Proof. destruct who, e; auto. Qed.
Lemma fine_framed who x : fine x -> framed 16384 (pn who x).
Proof. intros F. destruct (put_reads who x [] F) as (R & _). unfold framed, pn. cbn [pc_text pc_head pc_load]. rewrite app_nil_r in R. exact R. Qed.
Lemma whole_app who l l' : whole_ who (l ++ l') = whole_ who l ++ flat_map pc_text l'.
Proof. unfold whole_. rewrite flat_map_app, app_assoc. reflexivity. Qed.
Lemma means_app c a b c2 l : means c (a ++ b) = Some (c2, l) -> exists c1 l1 l2, means c a = Some (c1, l1) /\ means c1 b = Some (c2, l2) /\ l = l1 ++ l2.
Proof.
  revert c l. induction a as [|z a IH]; intros c l M; cbn [app means] in *; [exists c, [], l; auto|]. destruct (mean1 c z) as [[c' y]|]; [|discriminate M]. destruct (means c' (a ++ b)) as [[c3 l3]|] eqn:E; [|discriminate M]. cbn in M. injection M as -> <-.
  destruct (IH _ _ E) as (c1 & l1 & l2 & -> & M2 & ->). cbn. destruct y; eauto 8.
Qed.

(** This end says a frame. *)
Lemma seat_say st who app k ko N No x k' y : Seat st who k N No -> Seat st (other who) ko No N -> p_says (u_end (w_u st) who) = true -> fine x ->
  observe who app Local (top_of (put who x)) (load_of (put who x)) (k_watch k) = Some (k_watch k') -> Still x (k_watch k) (k_watch k') -> mean1 (RefH2Watch.w_out (k_watch k)) x = Some (RefH2Watch.w_out (k_watch k'), y) ->
  half Local (w_seen (k_watch k')) = half Local (w_seen (k_watch k)) ++ msgs (one_ y) -> half Remote (w_seen (k_watch k')) = half Remote (w_seen (k_watch k)) ->
  RefH2Watch.w_in (k_watch k') = RefH2Watch.w_in (k_watch k) -> w_part_in (k_watch k') = None /\ w_part_out (k_watch k') = None ->
  k_heard k' = k_heard k /\ k_said k' = k_said k ++ octets_of (put who x) /\ k_left k' = k_left k ++ octets_of (put who x) /\ k_magic k' = k_magic k /\ k_rest k' = k_rest k ->
  exists st', WStep lim 16384 st (WSay who (length (w_txt st who)) (pn who x) (Some 4096%N) y) st' /\ Seat st' who k' (N ++ [x]) No /\ Seat st' (other who) ko No (N ++ [x]) /\ Flags st st'.
Proof.
  intros A B P F O S M Hl Hr I Pt (K1 & K2 & K3 & K4 & K5). destruct (se_parts _ _ _ _ _ A) as [P1 P2].
  destruct (say_unit _ _ _ _ _ _ _ (se_books _ _ _ _ _ A) P O S F P1 P2 M) as (u' & Sy & Bk & U1 & U2 & U3 & U4 & U5 & U6 & U7).
  assert (Un : understand lim (pn who x) (Some 4096%N) (HFXH2Wire.w_out st who) = Some ((RefH2Watch.w_out (k_watch k'), None), y)) by (rewrite (se_out _ _ _ _ _ A), (mean_is _ _ _ F), M; reflexivity).
  eexists. split; [apply WS_say; [exact (fine_framed _ _ F)|exact Un|exact Sy]|]. split; [|split].
  - destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in]; rewrite ?at_here, ?K1, ?K4, ?K5, ?I; auto.
    + apply Forall_app. auto.
    + rewrite map_app, A4. reflexivity.
    + rewrite whole_app, K2, A5. cbn [flat_map pn pc_text]. rewrite app_nil_r. reflexivity.
    + rewrite K2, K3, !length_app. lia.
    + rewrite U4. exact (means_snoc _ _ _ _ _ _ _ A10 M).
    + rewrite Hl, AL, U4, msgs_app. reflexivity.
    + rewrite U2, Hr. exact A12.
  - destruct B as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in]; rewrite ?at_other; auto.
    + destruct A1 as [X Y Z]. constructor; rewrite U1; auto.
    + rewrite U3. exact A10.
    + rewrite U3. exact AL.
    + rewrite length_app. lia.
    + rewrite firstn_app. replace (w_got st (other who) - length N) with 0 by lia. cbn [firstn]. rewrite app_nil_r, U2. exact A12.
    + rewrite firstn_app. replace (w_got st (other who) - length N) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact A13.
  - split; [|reflexivity]. cbn [w_u]. apply (both_ends _ who); [auto|]. rewrite U1. auto.
Qed.

(** It reads the next frame of the other. *)
Lemma seat_hear st who app k ko N No x l k' y rest : Seat st who k N No -> Seat st (other who) ko No N -> p_hears (u_end (w_u st) who) = true -> k_magic k = false -> skipn (w_got st who) No = x :: l ->
  k_rest k = octets_of (put (other who) x) ++ rest ->
  observe who app Remote (top_of (put (other who) x)) (load_of (put (other who) x)) (k_watch k) = Some (k_watch k') -> Still x (k_watch k) (k_watch k') -> mean1 (RefH2Watch.w_in (k_watch k)) x = Some (RefH2Watch.w_in (k_watch k'), y) ->
  half Remote (w_seen (k_watch k')) = half Remote (w_seen (k_watch k)) ++ msgs (one_ y) -> half Local (w_seen (k_watch k')) = half Local (w_seen (k_watch k)) ->
  RefH2Watch.w_out (k_watch k') = RefH2Watch.w_out (k_watch k) -> w_part_in (k_watch k') = None /\ w_part_out (k_watch k') = None ->
  k_heard k' = k_heard k /\ k_said k' = k_said k /\ k_left k' = k_left k /\ k_magic k' = false /\ k_rest k' = rest ->
  exists st', WStep lim 16384 st (WRead who (w_got st who) (pn (other who) x) (Some 4096%N) y true) st' /\ Seat st' who k' N No /\ Seat st' (other who) ko No N /\ Flags st st' /\ w_got st' who = S (w_got st who) /\ w_got st' (other who) = w_got st (other who).
Proof.
  intros A B P Mg Sk R O Sl M Hr Hl I Pt (K1 & K2 & K3 & K4 & K5). destruct (se_parts _ _ _ _ _ A) as [P1 P2].
  assert (No_ : No = firstn (w_got st who) No ++ x :: l) by (rewrite <- Sk; symmetry; apply firstn_skipn).
  assert (Lg : length (firstn (w_got st who) No) = w_got st who) by (apply firstn_length_le; exact (se_got _ _ _ _ _ A)).
  assert (Nx : firstn (S (w_got st who)) No = firstn (w_got st who) No ++ [x]).
  { rewrite No_ at 1. rewrite firstn_app, Lg, firstn_firstn. replace (S (w_got st who) - w_got st who) with 1 by lia. replace (Nat.min (S (w_got st who)) (w_got st who)) with (w_got st who) by lia. reflexivity. }
  assert (Fx : fine x) by (pose proof (se_fine _ _ _ _ _ B) as F; rewrite No_ in F; apply Forall_app in F as [_ F]; exact (Forall_inv F)).
  destruct (se_reads _ _ _ _ _ A) as (l0 & M0 & L0 & H0).
  assert (Nt : match y with Some z => nth_error (u_said (w_u st) (other who)) (u_read (w_u st) who) = Some z | None => True end).
  { destruct y as [z|]; [|exact Logic.I]. pose proof (se_means _ _ _ _ _ B) as T. rewrite No_ in T. apply means_app in T as (c1 & l1 & l2 & T1 & T2 & ->). rewrite M0 in T1. injection T1 as <- <-. cbn [means] in T2. rewrite M in T2.
    destruct (means _ l) as [[c3 l3]|]; [|discriminate T2]. cbn in T2. injection T2 as _ <-. rewrite nth_error_app2 by lia. replace (u_read (w_u st) who - length l0) with 0 by lia. reflexivity. }
  destruct (hear_unit _ _ _ _ _ _ _ (se_books _ _ _ _ _ A) P O Sl Fx P1 P2 M Nt) as (u' & Sy & Bk & U1 & U2 & U3 & U4 & U5 & U6 & U7).
  assert (Un : understand lim (pn (other who) x) (Some 4096%N) (HFXH2Wire.w_in st who) = Some ((RefH2Watch.w_in (k_watch k'), None), y)) by (rewrite (se_in _ _ _ _ _ A), (mean_is _ _ _ Fx), M; reflexivity).
  assert (Hd : k_heard k = whole_ (other who) (map (pn (other who)) (firstn (S (w_got st who)) No)) ++ rest).
  { pose proof (se_heard _ _ _ _ _ A) as H. rewrite Mg in H. rewrite H, Nx, map_app, whole_app, R. cbn [map flat_map pn pc_text]. rewrite app_nil_r, app_assoc. reflexivity. }
  assert (Tx : w_txt st (other who) = map (pn (other who)) No) by exact (se_txt _ _ _ _ _ B).
  eexists. split; [apply (WS_read _ _ st who (pn (other who) x) (Some 4096%N) y (RefH2Watch.w_in (k_watch k'), None) true u'); [| |exact Un|exact Sy]|].
  - rewrite Tx, No_, map_app, nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Lg, Nat.sub_diag. reflexivity.
  - rewrite Tx, (se_come _ _ _ _ _ A), Hd, length_app. unfold start_of, whole_. rewrite firstn_map, length_app. lia.
  - split; [|split; [|split; [|cbn [w_got]; rewrite at_here, at_other; auto]]].
    + destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in]; rewrite ?at_here, ?K1, ?K2, ?K3, ?K4, ?K5, ?I, ?U2; auto.
      * rewrite Hl. exact AL.
      * rewrite No_, length_app. cbn [length]. lia.
      * rewrite Nx. eexists. split; [exact (means_snoc _ _ _ _ _ _ _ M0 M)|]. rewrite length_app, U4, msgs_app, Hr, H0. split; [destruct y; cbn [length]; lia|reflexivity].
    + destruct B as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in]; rewrite ?at_other, ?U2, ?U3; auto.
      destruct A1 as [X Y Z]. constructor; rewrite U1; auto.
    + split; [|reflexivity]. cbn [w_u]. apply (both_ends _ who); [auto|]. rewrite U1. auto.
Qed.

(** ** What the program does with what has come *)
Lemma replay_mean c x c' ev : replay c [x] = Some (c', ev) -> exists y, mean1 c x = Some (c', y) /\ ev = msgs (one_ y).
Proof. destruct x as [| |i n|i fin pl|i fin d|l n]; cbn; try (intros [= <- <-]; eexists; split; reflexivity). destruct (HFHpack.decode _ _ _) as [[c1 fs]|]; [|discriminate]. cbn. intros [= <- <-]. eexists. split; reflexivity. Qed.
Definition own who (jobs : list job) := match who with Client => jobs | Server => [] end.
Definition Met who jobs (a b : watch) P Q := match who with Client => Duo jobs a b P Q | Server => Duo jobs b a Q P end.
Record Passed who d x w w' : Prop := {
  pa_seen : observe who (judge who) d (top_of (put (match d with Local => who | Remote => other who end) x)) (load_of (put (match d with Local => who | Remote => other who end) x)) w = Some w';
  pa_still : Still x w w';
  pa_mean : exists y, mean1 (ctx d w) x = Some (ctx d w', y) /\ half d (w_seen w') = half d (w_seen w) ++ msgs (one_ y);
  pa_half : half (flip d) (w_seen w') = half (flip d) (w_seen w);
  pa_other : ctx (flip d) w' = ctx (flip d) w;
  pa_part : w_part_in w' = None /\ w_part_out w' = None }.
Lemma effect_passed who d x w w' : effect who d x w w' -> observe who (judge who) d (top_of (put (match d with Local => who | Remote => other who end) x)) (load_of (put (match d with Local => who | Remote => other who end) x)) w = Some w' -> Passed who d x w w'.
Proof.
  intros E O. constructor; [exact O|exact (effect_still _ _ _ _ _ E)| |exact (proj2 (ef_other _ _ _ _ _ E))|exact (proj1 (ef_other _ _ _ _ _ E))|exact (ef_part _ _ _ _ _ E)]. destruct (ef_ctx _ _ _ _ _ E) as (ev & R & ->). destruct (replay_mean _ _ _ _ R) as (y & M & ->). exists y. auto.
Qed.
Lemma met_says who jobs a b P Q f : Met who jobs a b P Q -> next_out who (own who jobs) a = Some f -> exists x a', f = put who x /\ fine x /\ say_frames (length (octets_of f)) who (judge who) (octets_of f) a = Some a' /\ Passed who Local x a a' /\ Met who jobs a' b (P ++ [x]) Q.
Proof.
  destruct who; intros A N; [destruct (client_says _ _ _ _ _ _ A N) as (x & a' & E & _ & Fx & S & Ef & A')|destruct (server_says _ _ _ _ _ _ A N) as (x & a' & E & _ & Fx & S & Ef & A')];
    exists x, a'; (split; [exact E|]; split; [exact Fx|]; split; [exact S|]; split; [|exact A']); apply effect_passed; try exact Ef; subst f.
  - rewrite (proj2 (proj2 (proj2 (put_reads Client x [] Fx)))) in S. exact S.
  - rewrite (proj2 (proj2 (proj2 (put_reads Server x [] Fx)))) in S. exact S.
Qed.
Lemma met_hears who jobs a b P y Q : Met who jobs a b P (y :: Q) -> w_due a = [] -> fine y /\ exists a', Passed who Remote y a a' /\ Met who jobs a' b P Q.
Proof.
  destruct who; intros A Du.
  - split; [exact (Forall_inv (wy_fine _ _ _ _ _ (du_down _ _ _ _ _ A)))|]. destruct (client_takes _ _ _ _ _ _ A) as (a' & O). exists a'. destruct (client_hears _ _ _ _ _ _ _ A Du O) as [Ef A']. split; [|exact A']. apply effect_passed; [exact Ef|exact O].
  - split; [exact (Forall_inv (wy_fine _ _ _ _ _ (du_up _ _ _ _ _ A)))|]. destruct (server_takes _ _ _ _ _ _ A) as (a' & O). exists a'. destruct (server_hears _ _ _ _ _ _ _ A Du O) as [Ef A']. split; [|exact A']. apply effect_passed; [exact Ef|exact O].
Qed.
Lemma met_free who jobs a b P Q : Met who jobs a b P Q -> w_part_in a = None /\ w_part_out a = None.
Proof. destruct who; intros A; [exact (wy_free _ _ _ _ _ (du_up _ _ _ _ _ A))|exact (wy_free _ _ _ _ _ (du_down _ _ _ _ _ A))]. Qed.
Lemma met_leaves who jobs a b P Q : Met who jobs a b P Q -> through who (own who jobs) a = true -> exists x, farewell who 0 a = put who x /\ fine x /\
  say_frames (length (octets_of (farewell who 0 a))) who (judge who) (octets_of (farewell who 0 a)) a = Some a /\ Passed who Local x a a /\ Met who jobs a b (P ++ [x]) Q.
Proof.
  destruct who; [|discriminate]. intros A _. destruct (client_leaves _ _ _ _ _ A) as (E & S & A'). exists (RefH2Notes.Bye 0 0). assert (F : fine (RefH2Notes.Bye 0 0)) by (cbn; lia).
  split; [exact E|]. split; [exact F|]. split; [exact S|]. split; [|exact A']. constructor.
  - rewrite E, (proj2 (proj2 (proj2 (put_reads Client _ [] F)))) in S. exact S.
  - cbn. auto.
  - eexists. split; [reflexivity|]. cbn [one_ msgs flat_map snd]. rewrite app_nil_r. reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (met_free Client _ _ _ _ _ A).
Qed.

Lemma mo_app s0 h s1 h' s2 : Mo s0 h s1 -> Mo s1 h' s2 -> Mo s0 (h ++ h') s2.
Proof.
  intros [A KA] [B KB]. split; [|apply Forall_app; auto]. clear KA KB. induction B as [|t s e s' B IH S]; [rewrite app_nil_r; exact A|]. rewrite app_assoc. econstructor; eassumption.
Qed.
Lemma pump_wire jobs who fuel : forall st k ko N No z k' ph, Seat st who k N No -> Seat st (other who) ko No N -> p_says (u_end (w_u st) who) = true -> p_hears (u_end (w_u st) who) = true ->
  Met who jobs (k_watch k) (k_watch ko) (skipn (w_got st (other who)) N) (skipn (w_got st who) No) -> k_heard k ++ z = k_said ko -> pump fuel who (own who jobs) k = (k', ph) -> (forall r, ph <> Failed r) ->
  exists h st' N', Mo st h st' /\ Seat st' who k' N' No /\ Seat st' (other who) ko No N' /\ Flags st st' /\ Met who jobs (k_watch k') (k_watch ko) (skipn (w_got st' (other who)) N') (skipn (w_got st' who) No) /\ exists l, N' = N ++ l.
Proof.
  assert (Say : forall st k ko N No x a' k', Seat st who k N No -> Seat st (other who) ko No N -> p_says (u_end (w_u st) who) = true -> fine x -> Passed who Local x (k_watch k) a' -> Met who jobs a' (k_watch ko) (skipn (w_got st (other who)) N ++ [x]) (skipn (w_got st who) No) ->
    k_watch k' = a' -> say who (judge who) (octets_of (put who x)) k = Some k' -> exists h st' N', Mo st h st' /\ Seat st' who k' N' No /\ Seat st' (other who) ko No N' /\ Flags st st' /\ Met who jobs (k_watch k') (k_watch ko) (skipn (w_got st' (other who)) N') (skipn (w_got st' who) No) /\ exists l, N' = N ++ l).
  { intros st k ko N No x a' k' A B Ps Fx [O Sl (y & M & Hl) Hr I Pt] Mt Ew S. subst a'. destruct (say_fields _ _ _ _ _ S) as (H1 & H2 & H3 & H4 & H5).
    destruct (seat_say st who (judge who) k ko N No x k' y A B Ps Fx O Sl M Hl Hr I Pt ltac:(auto)) as (st' & W & A' & B' & Fl). pose proof W as W0. inversion W0; subst.
    eexists _, _, (N ++ [x]). split; [exact (mo_one _ _ _ W eq_refl)|]. split; [exact A'|]. split; [exact B'|]. split; [exact Fl|]. cbn [w_got].
    rewrite skipn_app. replace (w_got st (other who) - length N) with 0 by (pose proof (se_got _ _ _ _ _ B); lia). split; [exact Mt|eauto]. }
  induction fuel as [|fuel IH]; intros st k ko N No z k' ph A B Ps Ph Mt Hz E Nf.
  all: cbn [pump] in E; destruct (next_out who (own who jobs) (k_watch k)) as [f|] eqn:Nx;
    [destruct (met_says _ _ _ _ _ _ _ Mt Nx) as (x & a' & -> & Fx & S & Pa & Mt'); destruct (say_does _ _ _ _ _ S) as (k2 & S2 & E2 & _); rewrite S2 in E; injection E as <- <-; exact (Say _ _ _ _ _ _ _ _ A B Ps Fx Pa Mt' E2 S2)|].
  all: destruct (through who (own who jobs) (k_watch k)) eqn:Th;
    [destruct (met_leaves _ _ _ _ _ _ Mt Th) as (x & Ef & Fx & S & Pa & Mt'); destruct (say_does _ _ _ _ _ S) as (k2 & S2 & E2 & _); injection E as <- <-; unfold leave; rewrite S2; rewrite Ef in S2; exact (Say _ _ _ _ _ _ _ _ A B Ps Fx Pa Mt' E2 S2)|].
  all: destruct (hear who (judge who) k) as [|r|k2] eqn:Hk;
    [injection E as <- <-; exists [], st, N; split; [apply mo_none|]; split; [exact A|]; split; [exact B|]; split; [split; [auto|reflexivity]|split; [exact Mt|exists []; now rewrite app_nil_r]]|injection E as _ <-; destruct (Nf r); reflexivity|].
  { injection E as _ <-. destruct (Nf Stuck). reflexivity. }
  pose proof Hz as Hz0. rewrite (se_said _ _ _ _ _ B), (se_txt _ _ _ _ _ B) in Hz. pose proof (se_heard _ _ _ _ _ A) as Hd. unfold hear in Hk. destruct (k_magic k) eqn:Mg.
  - destruct Hd as (Sv & G0 & Hd). rewrite Hd in Hz. unfold whole_ in Hz. assert (Pf : preface (other who) = magic) by (rewrite Sv; reflexivity). rewrite Pf in Hz. pose proof (expect_start _ _ _ _ Hz) as X.
    destruct (expect false magic (k_rest k)) as [|e|b0 r]; [discriminate Hk|discriminate Hk|]. injection Hk as <-. destruct X as [X1 X2].
    assert (A2 : Seat st who (Link (k_watch k) (k_heard k) false r (k_said k) (k_left k)) N No).
    { destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; auto. cbn [k_magic k_heard k_rest]. rewrite G0. cbn [firstn map]. unfold whole_. cbn [flat_map]. rewrite app_nil_r, Pf, Hd. exact X1. }
    apply (IH st _ ko N No z k' ph A2 B Ps Ph Mt); [|exact E|exact Nf]. cbn [k_heard]. rewrite Hd, (se_said _ _ _ _ _ B), (se_txt _ _ _ _ _ B). unfold whole_. rewrite Pf. exact Hz.
  - pose proof (quiet_due _ _ _ Nx) as Du. assert (Sp : whole_ (other who) (map (pn (other who)) No) = whole_ (other who) (map (pn (other who)) (firstn (w_got st who) No)) ++ flat_map pc_text (map (pn (other who)) (skipn (w_got st who) No))) by (rewrite <- whole_app, <- map_app, firstn_skipn; reflexivity). rewrite Sp, Hd, <- app_assoc in Hz. apply app_inv_head in Hz. clear Sp.
    destruct (skipn (w_got st who) No) as [|x l] eqn:Sk.
    { cbn [map flat_map] in Hz. apply app_eq_nil in Hz as [Hz _]. rewrite Hz in Hk. discriminate Hk. }
    destruct (met_hears _ _ _ _ _ _ _ Mt Du) as (Fx & a' & Pa & Mt'). cbn [map flat_map pn pc_text] in Hz.
    destruct (HFH2Envelope.extract 16384 (k_rest k)) as [|f|h pl rest] eqn:Ex; [discriminate Hk|discriminate Hk|].
    pose proof (HFXH2Wire.extract_more _ _ z _ _ _ Ex) as X. rewrite Hz in X. rewrite (proj1 (put_reads (other who) x _ Fx)) in X. injection X as Eh El Er. subst h pl. rewrite Er in Hz. rewrite app_assoc in Hz. apply app_inv_tail in Hz.
    pose proof (pa_seen _ _ _ _ _ Pa) as O. cbn iota in O. rewrite O in Hk. injection Hk as <-. destruct (pa_mean _ _ _ _ _ Pa) as (y & M & Hr).
    destruct (seat_hear st who (judge who) k ko N No x l (Link a' (k_heard k) false rest (k_said k) (k_left k)) y rest A B Ph Mg Sk Hz O (pa_still _ _ _ _ _ Pa) M Hr (pa_half _ _ _ _ _ Pa) (pa_other _ _ _ _ _ Pa) (pa_part _ _ _ _ _ Pa) ltac:(cbn; auto)) as (st1 & W & A1 & B1 & [Fl1 Fl2] & G1 & G2).
    destruct (IH st1 _ ko N No z k' ph A1 B1) as (h & st2 & N2 & W2 & A2 & B2 & [Gl1 Gl2] & Mt2); auto.
    + rewrite (proj1 (Fl1 who)). exact Ps.
    + rewrite (proj2 (Fl1 who)). exact Ph.
    + rewrite G1, G2. cbn [k_watch]. replace (skipn (S (w_got st who)) No) with l; [exact Mt'|]. rewrite <- (Nat.add_1_r (w_got st who)), Nat.add_comm, <- skipn_skipn, Sk. reflexivity.
    + exists ([WRead who (w_got st who) (pn (other who) x) (Some 4096%N) y true] ++ h), st2, N2. split; [exact (mo_app _ _ _ _ _ (mo_one _ _ _ W (conj eq_refl eq_refl)) W2)|]. split; [exact A2|]. split; [exact B2|]. split; [|exact Mt2].
      split; [intros e; split; [rewrite (proj1 (Gl1 e)); apply Fl1|rewrite (proj2 (Gl1 e)); apply Fl1]|intros e; rewrite Gl2; apply Fl2].
Qed.

(** ** One step of a program *)
Lemma put_known st who k N No : Seat st who k N No -> w_put st who = length (k_said k) - length (k_left k).
Proof. intros A. pose proof (se_put _ _ _ _ _ A). lia. Qed.
Lemma seat_link st who k k' N No : Seat st who k N No -> k_watch k' = k_watch k -> k_heard k' = k_heard k -> k_magic k' = k_magic k -> k_rest k' = k_rest k -> k_said k' = k_said k -> k_left k' = k_left k -> Seat st who k' N No.
Proof. intros A E1 E2 E3 E4 E5 E6. destruct k, k'. cbn in *. subst. exact A. Qed.
Lemma flags_trans a b c : Flags a b -> Flags b c -> Flags a c.
Proof. intros [A1 A2] [B1 B2]. split; [intros e; split; [rewrite (proj1 (B1 e)); apply A1|rewrite (proj2 (B1 e)); apply A1]|intros e; rewrite B2; apply A2]. Qed.
Definition Goes jobs st who k' ko N No st' N' := Seat st' who k' N' No /\ Seat st' (other who) ko No N' /\ Flags st st' /\ Met who jobs (k_watch k') (k_watch ko) (skipn (w_got st' (other who)) N') (skipn (w_got st' who) No) /\ exists l, N' = N ++ l.
Lemma forward_wire jobs who st m k ko N No z : m_who m = who -> m_jobs m = own who jobs -> Seat st who k N No -> Seat st (other who) ko No N -> p_says (u_end (w_u st) who) = true -> p_hears (u_end (w_u st) who) = true ->
  Met who jobs (k_watch k) (k_watch ko) (skipn (w_got st (other who)) N) (skipn (w_got st who) No) -> k_heard k ++ z = k_said ko -> (forall r, m_phase (go_forward m k) <> Failed r) ->
  exists h st' N', Mo st h st' /\ Goes jobs st who (m_link (go_forward m k)) ko N No st' N'.
Proof.
  intros E1 E2 A B Ps Ph Mt Hz Nf. unfold go_forward in *. rewrite E1, E2 in *. destruct (pump _ _ _ _) as [k' ph] eqn:E. cbn [m_link m_phase] in *.
  destruct (pump_wire jobs who _ st k ko N No z k' ph A B Ps Ph Mt Hz E Nf) as (h & st' & N' & W & A' & B' & F & Mt' & L). exists h, st', N'. split; [exact W|]. repeat (split; [assumption|]). exact L.
Qed.
Lemma does_wire jobs who st m ko N No gone v a m' : m_who m = who -> m_jobs m = own who jobs -> Seat st who (m_link m) N No -> Seat st (other who) ko No N -> p_says (u_end (w_u st) who) = true -> p_hears (u_end (w_u st) who) = true -> (m_phase m = Live -> w_net st who = true) ->
  Met who jobs (k_watch (m_link m)) (k_watch ko) (skipn (w_got st (other who)) N) (skipn (w_got st who) No) -> k_heard (m_link m) ++ v ++ k_left ko = k_said ko -> does gone v m a m' -> a <> End -> (forall r, m_phase m' <> Failed r) ->
  exists h st' N', Mo st h st' /\ Goes jobs st who (m_link m') ko N No st' N'.
Proof.
  intros E1 E2 A B Ps Ph Nt Mt Hz X Ne Nf. inversion X as [w n N1 N0 Ln|y r N1 Ny Er|N1 G|rs N1]; subst a m'.
  - assert (Lf : k_left (m_link m) = w) by (unfold mux_next in N1; destruct (k_left (m_link m)); [destruct (m_phase m); try discriminate; destruct (m_show m); discriminate|now injection N1 as <-]).
    assert (W : exists st1, WStep lim 16384 st (WWrite who n) st1 /\ Seat st1 who (written n (m_link m)) N No /\ Seat st1 (other who) ko No N /\ Flags st st1 /\ w_got st1 = w_got st).
    { eexists. split; [apply WS_write; [exact Ps|exact N0|rewrite <- (se_said _ _ _ _ _ A); pose proof (se_put _ _ _ _ _ A); rewrite Lf in *; lia]|]. split; [|split; [|split; [split; [split; reflexivity|reflexivity]|reflexivity]]].
      - destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in written k_watch k_heard k_magic k_rest k_said k_left]; auto. rewrite at_here, length_skipn, Lf in *. lia.
      - destruct B as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in]; auto. rewrite at_other. exact A6. }
    destruct W as (st1 & W & A1 & B1 & F1 & G1). pose proof (mo_one _ _ _ W ltac:(exact Logic.I)) as W1.
    assert (Same : exists h st' N', Mo st h st' /\ Goes jobs st who (written n (m_link m)) ko N No st' N') by (exists [WWrite who n], st1, N; split; [exact W1|]; repeat (split; [assumption|]); rewrite G1; split; [exact Mt|exists []; now rewrite app_nil_r]).
    unfold mux_did in *. destruct (m_phase m); [|exact Same|exact Same]. destruct (k_left (written n (m_link m))); [|exact Same].
    destruct (forward_wire jobs who st1 m (written n (m_link m)) ko N No (v ++ k_left ko)) as (h & st' & N' & W2 & A2 & B2 & F2 & Mt2); auto; [rewrite (proj1 (proj1 F1 who)); exact Ps|rewrite (proj2 (proj1 F1 who)); exact Ph|rewrite G1; exact Mt|].
    exists ([WWrite who n] ++ h), st', N'. split; [exact (mo_app _ _ _ _ _ W1 W2)|]. split; [exact A2|]. split; [exact B2|]. split; [exact (flags_trans _ _ _ F1 F2)|exact Mt2].
  - destruct (idle_reads _ N1) as [Lv Lf]. subst v. unfold mux_did in *. rewrite Lv, Lf in *.
    assert (W : exists st1, WStep lim 16384 st (WArrive (other who) (length y)) st1 /\ Seat st1 who (came_in y (m_link m)) N No /\ Seat st1 (other who) ko No N /\ Flags st st1 /\ w_got st1 = w_got st).
    { eexists. split; [apply WS_arrive; rewrite ?other_twice; [exact Ph|exact (Nt eq_refl)|destruct y; [now destruct Ny|cbn; lia]|rewrite (se_come _ _ _ _ _ A), (put_known _ _ _ _ _ B), <- Hz, !length_app; lia]|].
      split; [|split; [|split; [split; [split; reflexivity|reflexivity]|reflexivity]]].
      - destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in came_in k_watch k_heard k_magic k_rest k_said k_left]; auto; [rewrite at_here, length_app, A7; reflexivity|].
        destruct (k_magic (m_link m)); [destruct A13 as (H1 & H2 & H3); rewrite H3; auto|rewrite A13, app_assoc; reflexivity].
      - destruct B as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; cbn [w_u w_txt w_put w_come w_got HFXH2Wire.w_out HFXH2Wire.w_in]; auto. rewrite at_other. exact A7. }
    destruct W as (st1 & W & A1 & B1 & F1 & G1). pose proof (mo_one _ _ _ W ltac:(exact Logic.I)) as W1.
    destruct (forward_wire jobs who st1 m (came_in y (m_link m)) ko N No (r ++ k_left ko)) as (h & st' & N' & W2 & A2 & B2 & F2 & Mt2); auto; [rewrite (proj1 (proj1 F1 who)); exact Ps|rewrite (proj2 (proj1 F1 who)); exact Ph|rewrite G1; exact Mt|cbn [came_in k_heard]; rewrite <- Hz, <- !app_assoc; reflexivity|].
    exists ([WArrive (other who) (length y)] ++ h), st', N'. split; [exact (mo_app _ _ _ _ _ W1 W2)|]. split; [exact A2|]. split; [exact B2|]. split; [exact (flags_trans _ _ _ F1 F2)|exact Mt2].
  - now destruct Ne.
  - exists [], st, N. split; [apply mo_none|]. split; [exact A|]. split; [exact B|]. split; [split; [split; reflexivity|reflexivity]|]. split; [exact Mt|exists []; now rewrite app_nil_r].
Qed.

(** ** The closed system *)
Lemma does_live gone v m a m' : does gone v m a m' -> m_phase m' = Live -> m_phase m = Live.
Proof.
  intros X L. inversion X as [w n N1 N0 Ln|y r N1 Ny Er|N1 G|rs N1]; subst; try exact (proj1 (idle_reads _ N1)); [|exact L].
  unfold mux_did in L. destruct (m_phase m) eqn:Q; [reflexivity|exact L..].
Qed.
(** It starts with the two SETTINGS. *)
Lemma blank_seat who : Seat wst0 who (blank_link who (match who with Server => true | Client => false end)) [] [].
Proof.
  constructor; [constructor; destruct who; reflexivity|split; reflexivity|constructor|reflexivity|destruct who; reflexivity|destruct who; reflexivity|destruct who; reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|cbn; lia|exists []; repeat split|].
  destruct who; [reflexivity|repeat split].
Qed.
Lemma hello_passed who k : say who (judge who) (octets_of (settings_frame who)) (blank_link who (match who with Server => true | Client => false end)) = Some k -> Still Hello watch0 (k_watch k) /\ RefH2Watch.w_out (k_watch k) = HFHpack.initial /\ RefH2Watch.w_in (k_watch k) = HFHpack.initial /\ w_seen (k_watch k) = [] /\ w_part_in (k_watch k) = None /\ w_part_out (k_watch k) = None.
Proof. intros S. pose proof (started_as who) as E. cbn iota in E. rewrite S in E. injection E as ->. destruct who; repeat split. Qed.
Section Closed.
Variable jobs : list job.
Hypothesis J : jobs_fine jobs.
Variables c0 s0 : mux.
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
Record Wired (c s : mux) (st : wst) (N M : list note) : Prop := {
  wi_c : Seat st Client (m_link c) N M;
  wi_s : Seat st Server (m_link s) M N;
  wi_met : Duo jobs (k_watch (m_link c)) (k_watch (m_link s)) (skipn (w_got st Server) N) (skipn (w_got st Client) M);
  wi_hears : forall e, p_hears (u_end (w_u st) e) = true;
  wi_says : p_says (u_end (w_u st) Server) = true /\ (p_says (u_end (w_u st) Client) = true \/ mux_next c = H2Finished /\ m_phase s <> Live);
  wi_net : (m_phase c = Live -> w_net st Client = true) /\ (m_phase s = Live -> w_net st Server = true) }.
Definition Ran h st := WRun lim 16384 h st /\ Forall kept_ev h.
Lemma ran_one h st e st' : Ran h st -> WStep lim 16384 st e st' -> kept_ev e -> Ran (h ++ [e]) st'.
Proof. intros [R K] S L. split; [econstructor; eassumption|apply Forall_app; auto]. Qed.
Lemma ran_more h st h' st' : Ran h st -> Mo st h' st' -> Ran (h ++ h') st'.
Proof. intros [A KA] [B KB]. split; [apply wrun_split; eauto|apply Forall_app; auto]. Qed.
Lemma opens_wired : exists h st, Ran h st /\ Wired c0 s0 st [Hello] [Hello].
Proof.
  destruct (start_duo jobs J) as (kc & ks & Sc & Ss & Du & _).
  pose proof Oc as X. unfold mux_client in X. destruct (_ && _); [|discriminate X]. unfold mux_open in X. cbn iota in X. rewrite Sc in X. injection X as X.
  pose proof Os as Y. unfold mux_server, mux_open in Y. rewrite Ss in Y. injection Y as Y.
  assert (Ob : forall who k, say who (judge who) (octets_of (settings_frame who)) (blank_link who (match who with Server => true | Client => false end)) = Some k -> observe who (judge who) Local (top_of (put who Hello)) (load_of (put who Hello)) watch0 = Some (k_watch k)).
  { intros who k S. unfold say in S. destruct (say_frames _ _ _ _ _) as [w|] eqn:E; [|discriminate S]. injection S as <-. change (settings_frame who) with (put who Hello) in E. rewrite (proj2 (proj2 (proj2 (put_reads who Hello [] Logic.I)))) in E. exact E. }
  destruct (hello_passed Client kc Sc) as (C1 & C2 & C3 & C5 & C4). destruct (hello_passed Server ks Ss) as (S1 & S2 & S3 & S5 & S4).
  destruct (seat_say wst0 Client (judge Client) (blank_link Client false) (blank_link Server true) [] [] Hello kc None (blank_seat Client) (blank_seat Server) eq_refl Logic.I (Ob Client kc Sc) C1) as (st1 & W1 & A1 & B1 & F1);
    [rewrite C2; reflexivity|rewrite C5; reflexivity|rewrite C5; reflexivity|exact C3|exact C4|exact (say_fields _ _ _ _ _ Sc)|].
  destruct (seat_say st1 Server (judge Server) (blank_link Server true) kc [] [Hello] Hello ks None B1 A1) as (st2 & W2 & A2 & B2 & F2);
    [rewrite (proj1 (proj1 F1 Server)); reflexivity|exact Logic.I|exact (Ob Server ks Ss)|exact S1|rewrite S2; reflexivity|rewrite S5; reflexivity|rewrite S5; reflexivity|exact S3|exact S4|exact (say_fields _ _ _ _ _ Ss)|].
  assert (G : w_got st2 = fun _ => 0) by (inversion W2; subst; cbn [w_got]; inversion W1; subst; reflexivity).
  pose proof (flags_trans _ _ _ F1 F2) as F. eexists _, st2. split; [refine (ran_one _ _ _ _ (ran_one _ _ _ _ (conj (WR_here _ _) (Forall_nil _)) W1 eq_refl) W2 eq_refl)|]. rewrite <- X, <- Y. constructor; cbn [m_link m_phase].
  - exact B2.
  - exact A2.
  - rewrite G. exact Du.
  - intros e. rewrite (proj2 (proj1 F e)). reflexivity.
  - split; [|left]; rewrite (proj1 (proj1 F _)); reflexivity.
  - split; intros _; rewrite (proj2 F); reflexivity.
Qed.
(** Every run of the two programs is an execution of the connection, with
    the state of the two ends as they have it. *)
Theorem closed_wire cuts t c s : closed cuts c0 s0 t c s -> exists h st N M, Ran h st /\ Wired c s st N M.
Proof.
  induction 1 as [|t c s a c' C (h & st & N & M & R & [Wc Ws Wm Wh [Ss Sc] [Nc Ns]]) X|t c s a s' C (h & st & N & M & R & [Wc Ws Wm Wh [Ss Sc] [Nc Ns]]) X].
  - destruct opens_wired as (h & st & R & W). eauto 6.
  - assert (C' : closed cuts c0 s0 (t ++ [(Client,a)]) c' s) by (econstructor; eassumption).
    destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & Jo). destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C') as (P' & Q' & u' & d' & Jo').
    destruct (ps_seat _ _ _ _ _ _ _ _ (jo_c _ _ _ _ _ _ _ _ Jo)) as [E1 E2]. destruct (closed_runs _ _ _ _ _ _ C) as [Hc Hs]. pose proof (runs_held _ _ _ (open_c _ _ Oc) Hc) as [_ _ Hin]. pose proof (runs_held _ _ _ (open_s _ Os) Hs) as [_ Hout _].
    assert (Sc' : p_says (u_end (w_u st) Client) = true) by (destruct Sc as [Sc|[Sc _]]; [exact Sc|inversion X; congruence]).
    assert (Hz : k_heard (m_link c) ++ unread Client t ++ k_left (m_link s) = k_said (m_link s)).
    { destruct (jo_read_c _ _ _ _ _ _ _ _ Jo) as (z & Z). unfold unread. cbn [other]. rewrite Z, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. rewrite <- Hin, <- Hout, Z, <- app_assoc. reflexivity. }
    assert (D : a = End \/ a <> End) by (destruct a; auto; right; discriminate). destruct D as [->|Ne].
    + inversion X as [| |N1 G|]; subst c'. destruct (idle_reads _ N1) as [Lv Lf]. unfold mux_did. rewrite Lv, Lf.
      exists (h ++ [WEnd Client false]), (Wst (w_u st) (w_txt st) (w_put st) (w_come st) (w_got st) (HFXH2Wire.w_out st) (HFXH2Wire.w_in st) (at_end (w_net st) Client false)), N, M. split; [apply (ran_one _ _ _ _ R); [apply WS_end; [apply Wh|auto|discriminate]|exact Logic.I]|].
      constructor; cbn [w_u w_got w_net m_link m_phase]; auto; try (destruct Wc; constructor; assumption); try (destruct Ws; constructor; assumption). split; [discriminate|]. intros L. exact (Ns L).
    + destruct (does_wire jobs Client st c (m_link s) N M _ _ _ _ E1 E2 Wc Ws Sc' (Wh Client) Nc Wm Hz X Ne (ps_never _ _ _ _ _ _ _ _ (jo_c _ _ _ _ _ _ _ _ Jo'))) as (h' & st' & N' & W & A & B & [F1 F2] & Mt & _).
      exists (h ++ h'), st', N', M. split; [exact (ran_more _ _ _ _ R W)|]. constructor; auto.
      * intros e. rewrite (proj2 (F1 e)). apply Wh.
      * split; [rewrite (proj1 (F1 Server)); exact Ss|left; rewrite (proj1 (F1 Client)); exact Sc'].
      * split; intros L; rewrite F2; [apply Nc|exact (Ns L)]. exact (does_live _ _ _ _ _ X L).
  - assert (C' : closed cuts c0 s0 (t ++ [(Server,a)]) c s') by (econstructor; eassumption).
    destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & Jo). destruct (closed_joined jobs J c0 s0 Oc Os _ _ _ _ C') as (P' & Q' & u' & d' & Jo').
    destruct (ps_seat _ _ _ _ _ _ _ _ (jo_s _ _ _ _ _ _ _ _ Jo)) as [E1 E2]. destruct (closed_runs _ _ _ _ _ _ C) as [Hc Hs]. pose proof (runs_held _ _ _ (open_c _ _ Oc) Hc) as [_ Hout _]. pose proof (runs_held _ _ _ (open_s _ Os) Hs) as [_ _ Hin].
    assert (Hz : k_heard (m_link s) ++ unread Server t ++ k_left (m_link c) = k_said (m_link c)).
    { destruct (jo_read_s _ _ _ _ _ _ _ _ Jo) as (z & Z). unfold unread. cbn [other]. rewrite Z, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. rewrite <- Hin, <- Hout, Z, <- app_assoc. reflexivity. }
    assert (D : a = End \/ a <> End) by (destruct a; auto; right; discriminate). destruct D as [->|Ne].
    + inversion X as [| |N1 G|]; subst s'. destruct (idle_reads _ N1) as [Lv Lf]. unfold mux_did. rewrite Lv, Lf.
      assert (Sc' : p_says (u_end (w_u st) Client) = true) by (destruct Sc as [Sc|[_ Sc]]; [exact Sc|now destruct Sc]).
      destruct G as [G|[G1 G2]].
      * exists (h ++ [WEnd Server false]), (Wst (w_u st) (w_txt st) (w_put st) (w_come st) (w_got st) (HFXH2Wire.w_out st) (HFXH2Wire.w_in st) (at_end (w_net st) Server false)), N, M. split; [apply (ran_one _ _ _ _ R); [apply WS_end; [apply Wh|auto|discriminate]|exact Logic.I]|].
        constructor; cbn [w_u w_got w_net m_link m_phase]; auto; try (destruct Wc; constructor; assumption); try (destruct Ws; constructor; assumption). split; [|discriminate]. intros L. exact (Nc L).
      * assert (Lc : k_left (m_link c) = [] /\ m_phase c <> Live) by (unfold mux_next in G1; destruct (k_left (m_link c)); [|discriminate G1]; destruct (m_phase c); [discriminate G1|split; [reflexivity|discriminate]..]). destruct Lc as [Lc Pc].
        eexists (h ++ [WStop Client; WEnd Server true]), _, N, M. split.
        { change [WStop Client; WEnd Server true] with ([WStop Client] ++ [WEnd Server true]). rewrite app_assoc. eapply ran_one; [eapply ran_one; [exact R|apply WS_stop, US_stop; exact Sc'|exact Logic.I]| |exact Logic.I]. apply WS_end; cbn [w_u w_net w_come w_put put_ u_end at_end other is_end p_hears p_says with_flags].
          - apply (Wh Server).
          - exact (Ns Lv).
          - intros _. split; [reflexivity|]. rewrite G2, Lc, !app_nil_r in Hz. pose proof (se_come _ _ _ _ _ Ws) as Q1. cbn [other] in Q1. rewrite Q1, (put_known _ _ _ _ _ Wc), Lc, Hz. cbn. lia. }
        constructor; cbn [w_u w_got w_net m_link m_phase]; auto.
        -- destruct Wc as [[X1 X2 X3] A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; auto. constructor; auto.
        -- destruct Ws as [[X1 X2 X3] A2 A3 A4 A5 A6 A7 A8 A9 A10 AL A11 A12 A13]. constructor; auto. constructor; auto.
        -- intros [|]; [exact (Wh Client)|exact (Wh Server)].
        -- split; [exact Ss|]. right. split; [exact G1|discriminate].
        -- split; [intros L; contradiction|discriminate].
    + destruct (does_wire jobs Server st s (m_link c) M N _ _ _ _ E1 E2 Ws Wc Ss (Wh Server) Ns Wm Hz X Ne (ps_never _ _ _ _ _ _ _ _ (jo_s _ _ _ _ _ _ _ _ Jo'))) as (h' & st' & M' & W & A & B & [F1 F2] & Mt & _).
      exists (h ++ h'), st', N, M'. split; [exact (ran_more _ _ _ _ R W)|]. constructor; auto.
      * intros e. rewrite (proj2 (F1 e)). apply Wh.
      * split; [rewrite (proj1 (F1 Server)); exact Ss|rewrite (proj1 (F1 Client))]. destruct Sc as [Sc|[Sc Sd]]; [left; exact Sc|right; split; [exact Sc|]]. intros L. exact (Sd (does_live _ _ _ _ _ X L)).
      * split; intros L; rewrite F2; [exact (Nc L)|apply Ns]. exact (does_live _ _ _ _ _ X L).
Qed.
End Closed.

(** ** What either program has taken in *)
Lemma all_kept h who : Forall kept_ev h -> Forall (fun x => snd x = true) (hears who (units_of h)).
Proof.
  induction h as [|e h IH] using rev_ind; intros K; [constructor|]. apply Forall_app in K as [K Ke]. pose proof (Forall_inv Ke) as Kv. rewrite units_snoc, hears_app. apply Forall_app. split; [exact (IH K)|].
  destruct e as [w n p k [[i y]|]|w m|w m|w n p k [[i y]|] kept|w|w c|w]; cbn; try constructor. destruct (is_end w who); constructor; [exact (proj2 Kv)|constructor].
Qed.
Lemma keeps_all {X Y} (us : list X) (hs : list (Y * bool)) : length us = length hs -> Forall (fun x => snd x = true) hs -> map fst (filter snd (combine us (map snd hs))) = us.
Proof. revert hs. induction us as [|u us IH]; intros [|[y k] hs] E F; try discriminate E; [reflexivity|]. inversion F as [|? ? K F']; subst. cbn in K. subst k. cbn. rewrite IH; auto. Qed.
Lemma seat_events h st who k N No : Ran h st -> Seat st who k N No -> (exists ko, Seat st (other who) ko No N) -> forall i,
  events_of (kept_units who i h) = HFH2Frames.project i (half Remote (w_seen (k_watch k))) /\ events_of (said_units who i h) = HFH2Frames.project i (half Local (w_seen (k_watch k))).
Proof.
  intros [R K] A [ko B] i. pose proof (wire_units _ _ _ _ R) as U. destruct (read_said _ _ who U) as (S1 & S2 & S3 & S4). destruct (carried_units _ _ _ _ R who) as [C1 C2]. split.
  - assert (E : kept_units who i h = stream_units i (read_units who h)).
    { unfold kept_units, flags_of. rewrite keeps_all; [reflexivity| |exact (all_kept _ _ K)]. unfold read_units. rewrite <- (length_map (fun u => (u_sid u, u_item u))), uinsts_carried, <- C2, length_map. reflexivity. }
    rewrite E, events_project. unfold read_units. rewrite uinsts_carried, <- C2, S3. destruct (se_reads _ _ _ _ _ A) as (l & M & L & ->). pose proof (se_means _ _ _ _ _ B) as T. rewrite <- (firstn_skipn (w_got st who) No) in T.
    apply means_app in T as (c1 & l1 & l2 & T1 & _ & T2). rewrite M in T1. injection T1 as _ <-. rewrite T2, <- L, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity.
  - unfold said_units. rewrite events_project, uinsts_carried, <- C1, S1, (se_local _ _ _ _ _ A). reflexivity.
Qed.

(** The last of a stream with its end is the end of a whole message. *)
Lemma whole_last us u : fin_of (u_item u) = true -> exists k m, nth_error (parts (us ++ [u])) k = Some (m ++ [u]) /\ Whole_ (m ++ [u]).
Proof.
  intros F. induction us as [|v us (k & m & N & W)].
  - exists 0, []. assert (I : interim_unit u = false) by (unfold interim_unit; destruct (u_item u) as [[[[|]|] ?|? ? ?|]| |]; try reflexivity; discriminate F). cbn [app parts]. rewrite I. split; [reflexivity|]. exists [], u. auto.
  - cbn [app parts]. destruct (interim_unit v); [exists (S k), m; auto|]. exists 0, (v :: us). split; [reflexivity|]. exists (v :: us), u. auto.
Qed.
Definition ends_it (e : HFH2Frames.event) : bool := match e with Head f _ | Chunk f _ => f end.
Lemma events_fin us e : In e (events_of us) -> ends_it e = true -> exists us1 u us2, us = us1 ++ u :: us2 /\ fin_of (u_item u) = true.
Proof.
  intros I F. apply in_flat_map in I as (u & I & E). apply in_split in I as (us1 & us2 & ->). exists us1, u, us2. split; [reflexivity|].
  unfold event_of in E. destruct (u_item u) as [v| |g]; try destruct E. unfold for_stream in E. cbn [fst snd] in E. rewrite Nat.eqb_refl in E. destruct v as [[f|id] fs|f d z|]; try destruct E as [<-|[]]; try destruct E; exact F.
Qed.
Lemma full_last h a es : full h a es -> exists e, In e es /\ ends_it e = true.
Proof. intros [[_ ->]|(cs & d & -> & _)]; [exists (Head true h); cbn; auto|]. exists (Chunk true d). split; [right; apply in_or_app; right; now left|reflexivity]. Qed.

(** What an end has kept of a stream, if it has the end of it, is all that
    was said there, and its last message is delivered. *)
Lemma ended_kept h st who i e : Ran h st -> In e (events_of (kept_units who i h)) -> ends_it e = true -> Front (kept_units who i h) (said_units (other who) i h) ->
  kept_units who i h = said_units (other who) i h /\ exists k m, Delivered h who i k m.
Proof.
  intros [R _] I F (r & Er). destruct (events_fin _ _ I F) as (us1 & u & us2 & E & Fu).
  assert (Es : on i (says (other who) (units_of h)) = map u_item us1 ++ u_item u :: map u_item (us2 ++ r)).
  { rewrite (proj1 (carried_units _ _ _ _ R (other who))), <- uinsts_carried, <- on_stream. fold (said_units (other who) i h). rewrite Er, E, !map_app. cbn [map]. rewrite <- app_assoc. reflexivity. }
  destruct (after_fin _ _ _ _ (wire_units _ _ _ _ R) _ _ _ Es Fu) as [Z _]. apply map_eq_nil, app_eq_nil in Z as [-> ->]. rewrite app_nil_r in Er. split; [symmetry; exact Er|].
  destruct (whole_last us1 u Fu) as (k & m & N & W). exists k, (m ++ [u]). split; [rewrite E; exact N|exact W].
Qed.
Section Results.
Variable jobs : list job.
Hypothesis J : jobs_fine jobs.
Variables c0 s0 : mux.
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
(** Each run of the closed system, with its history: what the two programs
    have on record is what the history says was said and kept, on every
    stream; and a job that the client reports as answered has its response
    delivered, on the stream of the request, made of the frames in which
    the server generated it. *)
Theorem closed_execution cuts t c s : closed cuts c0 s0 t c s -> exists h st, WRun lim 16384 h st /\
  (forall i, events_of (said_units Client i h) = request_of Client i (w_seen (k_watch (m_link c))) /\ events_of (kept_units Client i h) = reply_of Client i (w_seen (k_watch (m_link c))) /\
             events_of (said_units Server i h) = reply_of Server i (w_seen (k_watch (m_link s))) /\ events_of (kept_units Server i h) = request_of Server i (w_seen (k_watch (m_link s)))) /\
  (forall i j n b, In (i, j) (RefH2.numbered 1 jobs) -> snd (result_of (k_watch (m_link c)) (i, j)) = Answered n b ->
     (exists k m, Delivered h Server i k m /\ kept_units Server i h = said_units Client i h) /\ (exists k m, Delivered h Client i k m /\ Generated h Server i k m /\ kept_units Client i h = said_units Server i h)) /\
  written_ Client h = length (wrote (by_side Client t)) /\ written_ Server h = length (wrote (by_side Server t)) /\ arrived_ Server h = length (came (by_side Client t)) /\ arrived_ Client h = length (came (by_side Server t)).
Proof.
  intros C. destruct (closed_wire jobs J c0 s0 Oc Os _ _ _ _ C) as (h & st & N & M & R & [Wc Ws Wm Wh Sa Nt]). exists h, st. split; [exact (proj1 R)|].
  pose proof (seat_events h st Client _ _ _ R Wc (ex_intro _ _ Ws)) as Ec. pose proof (seat_events h st Server _ _ _ R Ws (ex_intro _ _ Wc)) as Es.
  split; [intros i; destruct (Ec i) as [E1 E2], (Es i) as [E3 E4]; auto|]. split.
  - intros i j n b I An. destruct (result_is _ _ _ _ _ _ _ Wm I) as [_ Sy]. rewrite An in Sy. destruct Sy as (_ & _ & Fr & _ & Fq & _).
    pose proof (kept_said _ _ _ _ Server i (proj1 R)) as Fs. pose proof (kept_said _ _ _ _ Client i (proj1 R)) as Fc.
    destruct (full_last _ _ _ Fr) as (e & Ie & Ee). destruct (full_last _ _ _ Fq) as (q & Iq & Eq_). split.
    + destruct (ended_kept h st Server i q R) as [Ek (k & m & D)]; [rewrite (proj1 (Es i)); exact Iq|exact Eq_|exact Fs|]. exists k, m. auto.
    + destruct (ended_kept h st Client i e R) as [Ek (k & m & D)]; [rewrite (proj1 (Ec i)); exact Ie|exact Ee|exact Fc|]. exists k, m. split; [exact D|]. split; [|exact Ek]. exact (delivered_said _ _ _ _ _ _ _ _ (proj1 R) D).
  - destruct (closed_runs _ _ _ _ _ _ C) as [Hc Hs]. pose proof (runs_held _ _ _ (open_c _ _ Oc) Hc) as [_ Oc1 Ic1]. pose proof (runs_held _ _ _ (open_s _ Os) Hs) as [_ Os1 Is1].
    pose proof (records _ _ _ _ (proj1 R) Client) as Kc. pose proof (records _ _ _ _ (proj1 R) Server) as Ks. rewrite (kp_put _ _ _ _ _ Kc), (kp_put _ _ _ _ _ Ks), (kp_come _ _ _ _ _ Kc), (kp_come _ _ _ _ _ Ks).
    rewrite (put_known _ _ _ _ _ Wc), (put_known _ _ _ _ _ Ws), <- Oc1, <- Os1, !length_app. pose proof (se_come _ _ _ _ _ Wc) as Q1. pose proof (se_come _ _ _ _ _ Ws) as Q2. cbn [other] in Q1, Q2. rewrite Q1, Q2, Ic1, Is1. repeat split; lia.
Qed.
End Results.
