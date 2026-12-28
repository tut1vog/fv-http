(** One direction of QPACK between two ends: the encoder here, the decoder
    there, and what is on its way between them.

    HF's [HFQpackTransit.history] has both ends and the instructions that
    are under way.  [joined] adds the acknowledgments under way and the
    field sections that the peer has yet to read, which may come in any
    order from stream to stream and from the instructions (RFC 9204 §§2.1.2,
    2.2.1).  It is kept by everything that either end does, and from it
    follows that each step of the decoder succeeds: a section is parsed as
    it was meant ([joined_parses]), there is room for it among the blocked
    ones ([joined_begins]), and when the insertions are there it says what
    was written ([joined_says]).  When no instruction is under way, none is
    blocked ([joined_ready]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackBridge HFQpackDecode HFQpackTransit
  HFH3ControlWire RefH3Message RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Press.
Import ListNotations.

(** ** What has been said by the decoder and not yet been heard *)
Fixpoint replies e (fb : list feedback) : option encoder := match fb with [] => Some e | f :: r => match respond e f with Some e' => replies e' r | None => None end end.
Lemma replies_app e a b : replies e (a ++ b) = match replies e a with Some e' => replies e' b | None => None end.
Proof. revert e. induction a as [|f a IH]; intros e; [reflexivity|]. cbn [app replies]. now destruct (respond e f). Qed.
Lemma replies_least fb : forall e e', replies e fb = Some e' -> known e <= known e' /\ incl (outstanding e') (outstanding e) /\ dynamic e' = dynamic e /\ budget e' = budget e /\ (bounded e -> bounded e').
Proof.
  induction fb as [|f fb IH]; intros e e'; cbn [replies]; [intros [= <-]; repeat split; auto; apply incl_refl|]. destruct (respond e f) as [e1|] eqn:R; [|discriminate]. intros H.
  destruct (IH _ _ H) as (A & B & C & D & E), (feedback_progress _ _ _ R) as (A' & B' & C' & D'). split; [lia|]. split; [eapply incl_tran; eauto|]. split; [congruence|]. split; [congruence|]. intros Bd. apply E. eapply budget_step; [exact Bd|]. now apply signal with f.
Qed.
(** A section that is written now comes after all that. *)
Definition push e s := Encoder (dynamic e) (known e) (outstanding e ++ [s]) (budget e).
Lemma take_snoc id l s h r : take_first id l = Some (h,r) -> take_first id (l ++ [s]) = Some (h,r ++ [s]).
Proof.
  revert h r. induction l as [|x l IH]; intros h r; cbn [app take_first]; [discriminate|]. destruct (stream x =? id); [now intros [= <- <-]|].
  destruct (take_first id l) as [[a b]|]; [|discriminate]. rewrite (IH _ _ eq_refl). cbn. now intros [= <- <-].
Qed.
Lemma replies_push fb s : forall e e', replies e fb = Some e' -> replies (push e s) fb = Some (if existsb (fun f => match f with Cancel i => i =? stream s | _ => false end) fb then e' else push e' s).
Proof.
  induction fb as [|f fb IH]; intros e e'; cbn [replies existsb]; [now intros [= <-]|]. destruct (respond e f) as [e1|] eqn:R; [|discriminate]. intros H.
  destruct f as [i|i|n]; cbn [respond push dynamic known outstanding budget] in *.
  - destruct (take_first i (outstanding e)) as [[h r]|] eqn:T; [|discriminate]. rewrite (take_snoc _ _ _ _ _ T). injection R as <-. exact (IH _ _ H).
  - injection R as <-. unfold remove_stream in *. rewrite filter_app. cbn [filter]. rewrite (Nat.eqb_sym i). destruct (stream s =? i); cbn [negb orb].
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

(** ** Entries keep their place *)
Lemma apply_dropped t c t' : apply_instruction t c = Some t' -> dropped t <= dropped t' /\ maximum t' = maximum t /\ forall i, dropped t' <= i < inserted t -> lookup t' i = lookup t i.
Proof.
  destruct c; cbn [apply_instruction]; [destruct (_ <=? _); [|discriminate]|destruct (resolve _ _); [|discriminate]; destruct (_ <=? _); [|discriminate]..]; intros [= <-];
    (split; [unfold resize, append, shrink; cbn [dropped]; lia|]); (split; [reflexivity|]); intros k [A B]; [now apply shrink_stable|now apply retained..].
Qed.
Lemma replay_keeps p t x v : replay p t x v -> dropped t <= dropped v /\ maximum v = maximum t /\ inserted t <= inserted v /\ forall i, dropped v <= i < inserted t -> lookup v i = lookup t i.
Proof.
  induction 1 as [t|t packet u suffix v E _ (A & B & C & D)]; [auto|]. unfold encoder_input in E. destruct (read_instruction _ _) as [[c r]|]; [|discriminate]. destruct (apply_instruction t c) as [w|] eqn:Ap; [|discriminate]. injection E as <- _.
  destruct (apply_dropped _ _ _ Ap) as (A' & B' & D'). pose proof (insertion_monotone _ _ _ Ap). split; [lia|]. split; [congruence|]. split; [lia|]. intros i I. rewrite D by lia. apply D'. lia.
Qed.
Lemma expand_agree t t' b ls : (forall i, In i (references b ls) -> lookup t' i = lookup t i) -> expand t' b ls = expand t b ls.
Proof.
  induction ls as [|l ls IH]; intros H; [reflexivity|]. cbn [expand references] in *. rewrite IH by (intros i I; apply H; destruct (referral b l); [now right|exact I]).
  replace (materialize t' b l) with (materialize t b l); [reflexivity|]. destruct l as [r|n r v|]; [| |reflexivity]; destruct r as [i|i|i]; try reflexivity; cbn [materialize fetch referral] in *;
    destruct (dynamic_index _ _) as [a|]; try reflexivity; now rewrite (H a (or_introl eq_refl)).
Qed.
Lemma used_many l : 32 * length l <= used l.
Proof. induction l as [|f l IH]; [cbn; lia|]. cbn [length used]. unfold cost. lia. Qed.
Lemma entries_few t : HFQpackTable.fits t -> length (entries t) <= maximum t / 32.
Proof. intros [A B]. pose proof (used_many (entries t)). apply Nat.div_le_lower_bound; lia. Qed.
Lemma minimum_met l : 0 < minimum l -> exists i, In i l /\ minimum l = S i.
Proof.
  induction l as [|x l IH]; cbn [minimum fold_right]; [lia|]. fold (minimum l). intros L. destruct (Nat.le_gt_cases (minimum l) (S x)) as [C|C]; [exists x; split; [now left|lia]|].
  destruct IH as (i & I & E); [lia|]. exists i. split; [now right|lia].
Qed.

(** ** The two ends *)
Definition nonzero (l : list section) := filter (fun s => negb (ric s =? 0)) l.
Definition put_at (due : nat -> list (section * list field)) id l := fun j => if j =? id then l else due j.
Record joined max bound e x fb d (due : nat -> list (section * list field)) : Prop := {
  jn_history : HFQpackTransit.history lim max bound e x d;
  jn_ok : encoder_ok e;
  jn_kept : dropped (dynamic e) <= known e;
  jn_max : maximum (dynamic e) = max /\ max < vlimit;
  jn_room : budget e = bound /\ allowance d = bound;
  jn_lag : reported d <= actual d;
  (** once the peer's acknowledgments are heard, what is outstanding is
      what the peer has yet to read *)
  jn_heard : exists e', replies e fb = Some e' /\ known e' = reported d /\ forall id, mine id (outstanding e') = nonzero (map fst (due id));
  jn_due : forall id s fs, In (s,fs) (due id) -> written_section max id s /\ expand (dynamic e) (base s) (lines s) = Some fs;
  jn_pending : forall s, In s (pending d) -> exists fs, In (s,fs) (due (stream s)) }.
Lemma joined_start max bound : max < vlimit -> joined max bound (fresh max bound) [] [] (init_decoder max bound) (fun _ => []).
Proof.
  intros L. constructor; cbn [fresh init_decoder dynamic known budget allowance reported pending outstanding resident_table]; auto; try lia.
  - constructor.
  - eapply encoder_invariant. constructor.
  - eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity.
  - intros id s fs [].
  - intros s [].
Qed.

Section Joined.
Variables (max bound : nat) (e : encoder) (x : bytes) (fb : list feedback) (d : decoder) (due : nat -> list (section * list field)).
Hypothesis J : joined max bound e x fb d due.
Lemma joined_replay : replay lim (resident_table d) x (dynamic e).
Proof. exact (in_transit _ _ _ _ _ _ (jn_history _ _ _ _ _ _ _ J)). Qed.
Lemma joined_table : maximum (resident_table d) = max.
Proof. destruct (replay_keeps _ _ _ _ joined_replay) as (_ & M & _). rewrite <- M. exact (proj1 (jn_max _ _ _ _ _ _ _ J)). Qed.
(** A section with references is outstanding. *)
Lemma due_outstanding id s fs : In (s,fs) (due id) -> 0 < ric s -> In s (outstanding e) /\ exists e', replies e fb = Some e' /\ known e' = reported d /\ In s (outstanding e').
Proof.
  intros I P. destruct (jn_heard _ _ _ _ _ _ _ J) as (e' & R & K & O). assert (X : In s (outstanding e')).
  { assert (Y : In s (mine id (outstanding e'))) by (rewrite O; apply filter_In; split; [apply in_map_iff; now exists (s,fs)|apply negb_true_iff, Nat.eqb_neq; lia]). now apply filter_In in Y. }
  split; [exact (proj1 (proj2 (replies_least _ _ _ R)) _ X)|eauto].
Qed.
Lemma due_live id s fs : In (s,fs) (due id) -> forall i, In i (refs s) -> dropped (dynamic e) <= i < ric s /\ ric s <= inserted (dynamic e).
Proof.
  intros I i R. destruct (jn_due _ _ _ _ _ _ _ J _ _ _ I) as [W X]. pose proof (live_reference _ _ _ _ _ X R) as [A B]. rewrite (ws_ric _ _ _ W). split; [split; [exact A|now apply minimum_above]|].
  unfold needed. apply minimum_spec. intros j Rj. exact (proj2 (live_reference _ _ _ _ _ X Rj)).
Qed.
Theorem joined_parses id s fs : In (s,fs) (due id) -> parse_section lim (resident_table d) id (block_in max s) = Some s.
Proof.
  intros I. destruct (jn_due _ _ _ _ _ _ _ J _ _ _ I) as [W X]. destruct (jn_max _ _ _ _ _ _ _ J) as [M L]. rewrite <- joined_table. apply section_back; [now rewrite joined_table|now rewrite joined_table|]. rewrite joined_table. intros P.
  assert (P' : 0 < minimum (refs s)) by (rewrite (ws_ric _ _ _ W) in P; exact P). destruct (minimum_met _ P') as (i & R & Q). destruct (due_live _ _ _ I _ R) as [A B].
  destruct (replay_keeps _ _ _ _ joined_replay) as (_ & _ & In_ & _). destruct (jn_ok _ _ _ _ _ _ _ J) as (F & _). pose proof (entries_few _ F) as En. rewrite M in En.
  pose proof (jn_kept _ _ _ _ _ _ _ J) as K. pose proof (jn_lag _ _ _ _ _ _ _ J) as Lg. destruct (due_outstanding _ _ _ I P) as (_ & e' & Re & Kn & _). destruct (replies_least _ _ _ Re) as (K' & _).
  assert (Rn : ric s = S i) by (rewrite (ws_ric _ _ _ W); exact Q). unfold actual, inserted in *. lia.
Qed.
Theorem joined_begins id s fs : In (s,fs) (due id) -> enqueue d s = Some (Decoder (resident_table d) (reported d) (pending d ++ [s]) (allowance d)).
Proof.
  intros I. unfold enqueue. rewrite (proj2 (Nat.leb_le _ _)); [reflexivity|]. destruct (jn_heard _ _ _ _ _ _ _ J) as (e' & R & K & O). destruct (replies_least _ _ _ R) as (_ & _ & _ & B & Bd).
  destruct (jn_ok _ _ _ _ _ _ _ J) as (_ & _ & _ & Be). specialize (Bd Be). destruct (jn_room _ _ _ _ _ _ _ J) as [R1 R2]. rewrite R2, <- R1, <- B. eapply Nat.le_trans; [|exact Bd]. unfold blocked_count. apply NoDup_incl_length; [apply NoDup_nodup|].
  intros j Bj. apply blocked_iff in Bj as (q & Iq & Eq & L). apply blocked_iff. exists q. assert (Q : exists g, In (q,g) (due (stream q))).
  { apply in_app_or in Iq as [Iq|[<-|[]]]; [exact (jn_pending _ _ _ _ _ _ _ J _ Iq)|]. exists fs. now rewrite (ws_stream _ _ _ (proj1 (jn_due _ _ _ _ _ _ _ J _ _ _ I))). }
  destruct Q as (g & Q). split; [|split; [exact Eq|pose proof (jn_lag _ _ _ _ _ _ _ J); lia]]. destruct (due_outstanding _ _ _ Q ltac:(lia)) as (_ & e2 & R3 & _ & Z). congruence.
Qed.
Theorem joined_says id s fs : In (s,fs) (due id) -> decode_section (resident_table d) false s = if inserted (resident_table d) <? ric s then Wait else Decoded fs.
Proof.
  intros I. destruct (jn_due _ _ _ _ _ _ _ J _ _ _ I) as [W X]. unfold decode_section. destruct (_ <? _) eqn:L; [reflexivity|]. apply Nat.ltb_ge in L. rewrite (ws_ric _ _ _ W), Nat.ltb_irrefl. cbn [andb orb].
  destruct (replay_keeps _ _ _ _ joined_replay) as (_ & _ & _ & Lk). rewrite (expand_agree (dynamic e)); [now rewrite X|]. intros i R. destruct (due_live _ _ _ I _ R) as [A B]. symmetry. apply Lk. lia.
Qed.
Theorem joined_ready id s fs : x = [] -> In (s,fs) (due id) -> (inserted (resident_table d) <? ric s) = false.
Proof.
  intros Ex I. pose proof joined_replay as R. rewrite Ex in R. apply equal_at_empty in R. rewrite R. apply Nat.ltb_ge. destruct (jn_due _ _ _ _ _ _ _ J _ _ _ I) as [W X]. rewrite (ws_ric _ _ _ W). unfold needed. apply minimum_spec. intros j Rj. exact (proj2 (live_reference _ _ _ _ _ X Rj)).
Qed.

(** ** Each step keeps it *)
Theorem joined_updates c e' wire : update e c e' -> read_instruction lim wire = Some (c,[]) -> joined max bound e' (x ++ wire) fb d due.
Proof.
  intros U R. pose proof U as (_ & t & A & Ev & E). pose proof (apply_dropped _ _ _ A) as (D & M & Lk). pose proof (insertion_monotone _ _ _ A) as Mo. destruct (jn_max _ _ _ _ _ _ _ J) as [M0 L0].
  assert (O' : encoder_ok e') by (eapply encoder_preserved; [exact (jn_ok _ _ _ _ _ _ _ J)|now apply HFQpackState.change with c]). constructor; auto.
  - eapply write_command; [exact (jn_history _ _ _ _ _ _ _ J)|]. exists c. auto.
  - pose proof (jn_kept _ _ _ _ _ _ _ J). rewrite E. cbn [dynamic known]. destruct (Nat.le_gt_cases (dropped t) (dropped (dynamic e))) as [C|C]; [lia|]. destruct (Ev (dropped t - 1) ltac:(lia) ltac:(lia)) as [X _]. lia.
  - rewrite E. cbn [dynamic]. split; [congruence|exact L0].
  - rewrite E. exact (jn_room _ _ _ _ _ _ _ J).
  - exact (jn_lag _ _ _ _ _ _ _ J).
  - destruct (jn_heard _ _ _ _ _ _ _ J) as (e1 & R1 & K1 & O1). exists (with_table e1 t). rewrite E. split; [exact (replies_table _ _ _ _ R1 Mo)|]. auto.
  - intros id s fs I. destruct (jn_due _ _ _ _ _ _ _ J _ _ _ I) as [W X]. split; [exact W|]. rewrite E. cbn [dynamic]. rewrite (expand_agree (dynamic e)); [exact X|]. intros i Ri. apply Lk. destruct (due_live _ _ _ I _ Ri) as [B1 B2]. split; [|lia].
    destruct (due_outstanding _ _ _ I ltac:(lia)) as [Os _]. pose proof (referenced_stays _ _ _ _ _ U (proj1 B1) Os Ri) as Z. now rewrite E in Z.
  - exact (jn_pending _ _ _ _ _ _ _ J).
Qed.
Theorem joined_emits id s fs e' : emit e s fs e' -> written_section max id s -> ~ In (Cancel id) fb -> joined max bound e' x fb d (put_at due id (due id ++ [(s,fs)])).
Proof.
  intros Em W N. pose proof Em as (R & X & B & E). assert (O' : encoder_ok e') by (eapply encoder_preserved; [exact (jn_ok _ _ _ _ _ _ _ J)|now apply fields with s fs]).
  assert (D : dynamic e' = dynamic e) by now rewrite E. constructor; rewrite ?D; auto.
  - eapply write_section; [exact (jn_history _ _ _ _ _ _ _ J)|exact Em].
  - rewrite E. exact (jn_kept _ _ _ _ _ _ _ J).
  - exact (jn_max _ _ _ _ _ _ _ J).
  - rewrite E. exact (jn_room _ _ _ _ _ _ _ J).
  - exact (jn_lag _ _ _ _ _ _ _ J).
  - destruct (jn_heard _ _ _ _ _ _ _ J) as (e1 & R1 & K1 & O1). unfold remember in E. destruct (ric s =? 0) eqn:Z.
    + exists e1. split; [rewrite E; now destruct e|]. split; [exact K1|]. intros j. rewrite O1. unfold put_at. destruct (Nat.eqb_spec j id) as [->|_]; [|reflexivity]. rewrite map_app. unfold nonzero. rewrite filter_app. cbn [map filter fst]. now rewrite Z, app_nil_r.
    + exists (push e1 s). split; [|split; [exact K1|]].
      * rewrite E. change (Encoder (dynamic e) (known e) (outstanding e ++ [s]) (budget e)) with (push e s). rewrite (replies_push _ _ _ _ R1). destruct (existsb _ fb) eqn:Y; [|reflexivity].
        apply existsb_exists in Y as (f & I & Q). destruct f as [|i|]; try discriminate. apply Nat.eqb_eq in Q. rewrite (ws_stream _ _ _ W) in Q. now subst i.
      * intros j. cbn [push outstanding]. rewrite mine_app, O1. unfold put_at, mine at 1. cbn [filter]. rewrite (ws_stream _ _ _ W). destruct (Nat.eqb_spec j id) as [->|Nj].
        { rewrite Nat.eqb_refl, map_app. unfold nonzero. rewrite filter_app. cbn [map filter fst]. now rewrite Z. }
        rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. now rewrite app_nil_r.
  - intros j q g. unfold put_at. destruct (Nat.eqb_spec j id) as [->|_]; [|apply (jn_due _ _ _ _ _ _ _ J)]. intros I. apply in_app_or in I as [I|[I|[]]]; [exact (jn_due _ _ _ _ _ _ _ J _ _ _ I)|]. injection I as <- <-. auto.
  - intros q I. destruct (jn_pending _ _ _ _ _ _ _ J _ I) as (g & G). exists g. unfold put_at. destruct (Nat.eqb_spec (stream q) id) as [Q|_]; [|exact G]. apply in_or_app. left. now rewrite <- Q.
Qed.
(** On a stream that the peer no longer reads. *)
Theorem joined_wasted id s fs e' : emit e s fs e' -> stream s = id -> In (Cancel id) fb \/ ric s = 0 -> joined max bound e' x fb d due.
Proof.
  intros Em W N. pose proof Em as (R & X & B & E). assert (O' : encoder_ok e') by (eapply encoder_preserved; [exact (jn_ok _ _ _ _ _ _ _ J)|now apply fields with s fs]).
  assert (D : dynamic e' = dynamic e) by now rewrite E. constructor; rewrite ?D; auto.
  - eapply write_section; [exact (jn_history _ _ _ _ _ _ _ J)|exact Em].
  - rewrite E. exact (jn_kept _ _ _ _ _ _ _ J).
  - exact (jn_max _ _ _ _ _ _ _ J).
  - rewrite E. exact (jn_room _ _ _ _ _ _ _ J).
  - exact (jn_lag _ _ _ _ _ _ _ J).
  - destruct (jn_heard _ _ _ _ _ _ _ J) as (e1 & R1 & K1 & O1). exists e1. split; [|auto]. rewrite E. unfold remember. destruct (Nat.eqb_spec (ric s) 0) as [Z|Z]; [now destruct e|]. destruct N as [N|N]; [|contradiction].
    change (Encoder (dynamic e) (known e) (outstanding e ++ [s]) (budget e)) with (push e s). rewrite (replies_push _ _ _ _ R1). replace (existsb _ fb) with true; [reflexivity|]. symmetry. apply existsb_exists. exists (Cancel id). split; [exact N|]. now rewrite W, Nat.eqb_refl.
  - exact (jn_due _ _ _ _ _ _ _ J).
  - exact (jn_pending _ _ _ _ _ _ _ J).
Qed.
(** The peer's acknowledgment is one that can be. *)
Theorem joined_hears f r : fb = f :: r -> exists e', respond e f = Some e' /\ joined max bound e' x r d due.
Proof.
  intros Ef. destruct (jn_heard _ _ _ _ _ _ _ J) as (e1 & R1 & K1 & O1). rewrite Ef in R1. cbn [replies] in R1. destruct (respond e f) as [e'|] eqn:R; [|discriminate]. exists e'. split; [reflexivity|].
  destruct (feedback_progress _ _ _ R) as (K & _ & D & B). constructor; rewrite ?D, ?B; eauto; try (now apply J).
  - eapply read_report; [exact (jn_history _ _ _ _ _ _ _ J)|exact R].
  - eapply encoder_preserved; [exact (jn_ok _ _ _ _ _ _ _ J)|now apply signal with f].
  - pose proof (jn_kept _ _ _ _ _ _ _ J). lia.
Qed.
Theorem joined_reads y chunk suffix c t : x = chunk ++ y -> read_instruction lim chunk = Some (c,suffix) -> apply_instruction (resident_table d) c = Some t ->
  joined max bound e (suffix ++ y) fb (Decoder t (reported d) (pending d) (allowance d)) due.
Proof.
  intros Ex R A. pose proof (insertion_monotone _ _ _ A) as M. destruct J as [H1 H2 H3 H4 H5 H6 H7 H8 H9]. constructor; auto.
  - eapply read_command with (chunk := chunk); [rewrite <- Ex; exact H1|]. exists c. split; [exact R|now constructor].
  - cbn [reported]. unfold actual in *. cbn [resident_table]. lia.
Qed.
Lemma joined_local op d' : decoder_step d op d' -> (forall c, op <> Instruction c) -> HFQpackTransit.history lim max bound e x d'.
Proof. intros S N. eapply local_event; [exact (jn_history _ _ _ _ _ _ _ J)|exact S|exact N]. Qed.
Theorem joined_begun id s fs : In (s,fs) (due id) -> joined max bound e x fb (Decoder (resident_table d) (reported d) (pending d ++ [s]) (allowance d)) due.
Proof.
  intros I. pose proof (joined_begins _ _ _ I) as B. pose proof (joined_local (Begin s) _ (begin_section _ _ _ B) ltac:(discriminate)) as H. destruct J as [H1 H2 H3 H4 H5 H6 H7 H8 H9]. constructor; auto.
  cbn [pending]. intros q Iq. apply in_app_or in Iq as [Iq|[<-|[]]]; [auto|]. exists fs. now rewrite (ws_stream _ _ _ (proj1 (H8 _ _ _ I))).
Qed.
Lemma nonzero_id id l : (forall s, In s l -> stream s = id) -> mine id (nonzero l) = nonzero l.
Proof. intros H. unfold mine. induction l as [|s l IH]; [reflexivity|]. unfold nonzero in *. cbn [filter]. destruct (negb _); [|apply IH; intros q I; apply H; now right]. cbn [filter]. rewrite (H s (or_introl eq_refl)), Nat.eqb_refl. f_equal. apply IH. intros q I. apply H. now right. Qed.
Theorem joined_delivers id s fs r : due id = (s,fs) :: r -> mine id (pending d) = [s] -> decode_section (resident_table d) false s = Decoded fs ->
  joined max bound e x (fb ++ match acknowledge s with Some f => [f] | None => [] end) (taken_out d s) (put_at due id r).
Proof.
  intros Du Mi De. assert (I : In (s,fs) (due id)) by (rewrite Du; now left). pose proof (ws_stream _ _ _ (proj1 (jn_due _ _ _ _ _ _ _ J _ _ _ I))) as Si. destruct (mine_first _ _ _ Mi) as [q Tk]. destruct (mine_take _ _ _ _ Tk) as (M1 & M2 & M3 & _ & _).
  assert (Mq : mine id q = []) by (rewrite Mi in M1; now injection M1 as <-). assert (T : taken_out d s = Decoder (resident_table d) (Nat.max (reported d) (ric s)) q (allowance d)) by (unfold taken_out; now rewrite Si, Tk).
  assert (Rs : ric s <= actual d) by exact (proj1 (proj2 (decode_valid _ _ _ _ De))).
  pose proof (joined_local (Deliver s fs (acknowledge s)) (taken_out d s) ltac:(rewrite T; apply deliver with false; [now rewrite Si|exact De]) ltac:(discriminate)) as H. rewrite T in *. destruct J as [H1 H2 H3 H4 H5 H6 (e1 & R1 & K1 & O1) H8 H9]. constructor; auto.
  - cbn [reported]. unfold actual in *. cbn [resident_table]. lia.
  - pose proof (O1 id) as Oi. rewrite Du in Oi. cbn [map fst] in Oi. unfold nonzero in Oi at 1. cbn [filter] in Oi. unfold acknowledge. cbn [reported]. destruct (Nat.eqb_spec (ric s) 0) as [Z|Z]; cbn [negb] in Oi.
    + exists e1. rewrite app_nil_r, Z, Nat.max_0_r. split; [exact R1|]. split; [exact K1|]. intros j. unfold put_at. destruct (Nat.eqb_spec j id) as [->|_]; [exact Oi|apply O1].
    + assert (X : exists rest, take_first id (outstanding e1) = Some (s,rest)).
      { destruct (take_first id (outstanding e1)) as [[h rest]|] eqn:F; [|exfalso]. { destruct (mine_take _ _ _ _ F) as (E & _). rewrite Oi in E. injection E as <- _. eauto. }
        rewrite take_first_none in F. assert (Y : In s (mine id (outstanding e1))) by (rewrite Oi; now left). apply filter_In in Y as [Y Q]. apply Nat.eqb_eq in Q. exact (F _ Y Q). }
      destruct X as (rest & X). destruct (mine_take _ _ _ _ X) as (N1 & N2 & _). exists (Encoder (dynamic e1) (Nat.max (known e1) (ric s)) rest (budget e1)). split; [rewrite replies_app, R1; cbn [replies respond]; now rewrite Si, X|]. split; [cbn [known]; congruence|].
      intros j. cbn [outstanding]. unfold put_at. destruct (Nat.eqb_spec j id) as [->|Nj]; [rewrite Oi in N1; now injection N1 as <-|rewrite N2 by exact Nj; apply O1].
  - intros j a g. unfold put_at. destruct (Nat.eqb_spec j id) as [->|_]; [|apply H8]. intros K. apply H8. rewrite Du. now right.
  - cbn [pending]. intros a K. destruct (H9 _ (M3 _ K)) as (g & G). exists g. unfold put_at. destruct (Nat.eqb_spec (stream a) id) as [E|_]; [|exact G]. exfalso. pose proof (mine_in id _ _ K E) as Y. rewrite Mq in Y. exact Y.
Qed.
Theorem joined_ceases id : joined max bound e x (fb ++ [Cancel id]) (drop_stream d id) (put_at due id []).
Proof.
  pose proof (joined_local (Abandon id (Some (Cancel id))) (drop_stream d id) (abandon d id _ (or_introl eq_refl)) ltac:(discriminate)) as H. destruct J as [H1 H2 H3 H4 H5 H6 (e1 & R1 & K1 & O1) H8 H9]. constructor; auto.
  - eexists. split; [rewrite replies_app, R1; reflexivity|]. split; [exact K1|]. intros j. cbn [outstanding]. rewrite dropped_mine. unfold put_at. destruct (j =? id); [reflexivity|apply O1].
  - intros j a g. unfold put_at. destruct (j =? id); [intros []|apply H8].
  - cbn [drop_stream pending]. intros a K. apply remove_spec in K as [K N]. destruct (H9 _ K) as (g & G). exists g. unfold put_at. now rewrite (proj2 (Nat.eqb_neq _ _) N).
Qed.
Theorem joined_counts : reported d < actual d -> joined max bound e x (fb ++ [Increment (catch_up d)]) (Decoder (resident_table d) (actual d) (pending d) (allowance d)) due.
Proof.
  intros L. assert (C : reported d + catch_up d = actual d) by (unfold catch_up; lia).
  assert (St : decoder_step d (Notify (catch_up d)) (Decoder (resident_table d) (actual d) (pending d) (allowance d))) by (rewrite <- C at 1; apply notify; unfold catch_up; lia).
  pose proof (joined_local _ _ St ltac:(discriminate)) as H. destruct (replay_keeps _ _ _ _ joined_replay) as (_ & _ & In_ & _). destruct J as [H1 H2 H3 H4 H5 H6 (e1 & R1 & K1 & O1) H8 H9]. constructor; auto.
  destruct (replies_least _ _ _ R1) as (_ & _ & D & _). exists (Encoder (dynamic e1) (known e1 + catch_up d) (outstanding e1) (budget e1)). split; [|split; [cbn [known reported]; lia|exact O1]].
  rewrite replies_app, R1. cbn [replies respond]. rewrite (proj2 (Nat.ltb_lt _ _)) by (unfold catch_up; lia). rewrite (proj2 (Nat.leb_le _ _)); [reflexivity|]. rewrite D, K1, C. exact In_.
Qed.
End Joined.
