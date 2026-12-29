(** * HFX112 (file HFXBudgetEx): one more setting makes the difference
    Two executions that differ only in the SETTINGS frame of the server.
    The client reads that frame, inserts one entry and writes a HEADERS
    frame that refers to it before any acknowledgment.  The server reads the
    frame first, so the section waits, then the insertion, and delivers.
    - [good_t]: the server announces capacity 64 and one blocked stream.
      Both ends satisfy [HFXBudget.H3Budgeted];
    - [gap_t]: the server announces capacity 64 only, so no stream may
      block.  Both ends satisfy [HFXConform.H3Conforms]
      ([gap_client_conforms], [gap_server_conforms]), and neither satisfies
      [H3Budgeted] for any numbers ([gap_client_not_budgeted],
      [gap_server_not_budgeted]).
    [late_t] (HFX129) is [good_t] with the client's reading of the server's
    control stream moved behind its use of the dynamic table.
    So the new condition can be met by an execution that uses the dynamic
    table, and it is strictly stronger than the old one.  The client
    announces nothing, which exercises both defaults in the other
    direction. *)
From Stdlib Require Import List Bool Arith NArith Permutation Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint
  HFH3ControlSettings HFXH3Cap HFXH3Static HFXConform HFXBudget.
From FvHttp Require Import HFXH3JointEx.
Import ListNotations.
Set Default Goal Selector "!".

Definition sec1 : section := SectionData 0 1 1 [Indexed (Before 0)].
Definition head : bytes := [x01; x03] ++ blk.
Definition events (pairs : settings_list) (frame : bytes) : list xev := [
  XSay AtClient 10 [x00] (UType 0) None;
  XSay AtClient 10 [x04; x00] (UFrame (FSettings [])) None;
  XSay AtServer 11 [x00] (UType 0) None;
  XSay AtServer 11 frame (UFrame (FSettings pairs)) None;
  XArrive AtClient 10 3;
  XRead AtServer 10 [x00] (UType 0);
  XRead AtServer 10 [x04; x00] (UFrame (FSettings []));
  XArrive AtServer 11 (S (length frame));
  XRead AtClient 11 [x00] (UType 0);
  XRead AtClient 11 frame (UFrame (FSettings pairs));
  XSay AtClient 2 [x02] (UType 2) None;
  XSay AtClient 2 [x3f; x21] (UIns (SetCapacity 64)) None;
  XSay AtClient 2 [x40; x01; x31] (UIns (Insert (v x31))) None;
  XSay AtClient 0 head (UFrame (FHeaders blk)) (Some [v x31]);
  XArrive AtClient 0 5;
  XRead AtServer 0 head (UFrame (FHeaders blk));
  XArrive AtClient 2 6;
  XRead AtServer 2 [x02] (UType 2);
  XRead AtServer 2 [x3f; x21] (UIns (SetCapacity 64));
  XRead AtServer 2 [x40; x01; x31] (UIns (Insert (v x31)));
  XDec AtServer (Deliver sec1 [v x31] (Some (Ack 0))) 0].

Definition good_pairs : settings_list := [(1, 64); (7, 1)].
Definition good_frame : bytes := [x04; x05; x01; x40; x40; x07; x01].
Definition gap_frame : bytes := [x04; x03; x01; x40; x40].
Definition good_t : list xev := snocs [] (events good_pairs good_frame).
Definition gap_t : list xev := snocs [] (events cap_pairs gap_frame).

Theorem good_run : exists s, XRun good_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.
Theorem gap_run : exists s, XRun gap_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** The two differ in the server's SETTINGS frame and in nothing else. *)
Theorem same_but_settings : exists a c d x y,
  good_t = a ++ XSay AtServer 11 good_frame (UFrame (FSettings good_pairs)) None :: x ++ XArrive AtServer 11 8 :: y ++
    XRead AtClient 11 good_frame (UFrame (FSettings good_pairs)) :: d /\
  gap_t = a ++ XSay AtServer 11 gap_frame (UFrame (FSettings cap_pairs)) None :: x ++ XArrive AtServer 11 6 :: y ++
    XRead AtClient 11 gap_frame (UFrame (FSettings cap_pairs)) :: d /\ c = length d /\ c = 11.
Proof. exists (firstn 3 good_t), 11, (skipn 10 good_t), (firstn 3 (skipn 4 good_t)), [XRead AtClient 11 [x00] (UType 0)]. repeat split; vm_compute; reflexivity. Qed.

(** ** Each end plays both parts *)
Ltac side := intros Hs; first [vm_compute in Hs; discriminate Hs | comp].
Ltac fow := lazymatch goal with
  | |- Out _ _ _ _ _ [] _ => apply Ou_here
  | |- Out _ _ _ _ _ _ _ => eapply out_eq; [fos|comp]
  end
with fos := lazymatch goal with
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UType _) _]) _ => eapply Ou_type; [fow|comp|side]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UIns _) _]) _ => eapply Ou_ins; [fow|comp|comp|upd]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFrame (FHeaders _)) _]) _ =>
      eapply Ou_head; [fow|comp|comp|comp|split; [comp|split; [comp|split; [vlia|reflexivity]]]]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFrame _) _]) _ => eapply Ou_frame; [fow|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UType _)]) _ => eapply Ou_rtype; [fow|comp|side]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ _]) _ => eapply Ou_rother; [fow|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XDec ?w _ _]) _ => eapply Ou_dec; fow
  | |- Out _ _ _ _ _ (_ ++ [_]) _ => eapply Ou_else; [fow|comp]
  end.
Ltac fir := lazymatch goal with
  | |- In_ _ _ _ _ _ [] _ => apply In_here
  | |- In_ _ _ _ _ _ _ _ => eapply in_eq; [fis|comp]
  end
with fis := lazymatch goal with
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UType _)]) _ => eapply In_rtype; [fir|comp|side]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UIns _)]) _ => eapply In_rins; [fir|comp|comp|eapply decoder_update; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFrame (FHeaders _))]) _ =>
      eapply In_rhead; [fir|comp|comp|comp|eapply begin_section; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFrame _)]) _ => eapply In_rframe; [fir|comp|comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Deliver ?sc ?fs _) _]) _ => eapply In_deliver; [fir|comp|eapply (deliver _ sc _ fs false); comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UType _) _]) _ => eapply In_stype; [fir|comp|side]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ _ _]) _ => eapply In_sother; [fir|comp|comp]
  | |- In_ _ _ _ _ _ (_ ++ [_]) _ => eapply In_else; [fir|comp]
  end.
Ltac open_t := cbv beta iota zeta delta [good_t gap_t snocs events].

(** The client writes with capacity 64 and room for one blocked stream; the
    server writes under both defaults.  This holds in both executions, as
    [Out] and [In_] do not look at the SETTINGS. *)
Lemma good_plays : (exists o, Out unlimited unlimited 64 1 AtClient good_t o) /\ (exists i, In_ unlimited unlimited 0 0 AtClient good_t i) /\
  (exists o, Out unlimited unlimited 0 0 AtServer good_t o) /\ (exists i, In_ unlimited unlimited 64 1 AtServer good_t i).
Proof. open_t. repeat split; eexists; first [fow|fir]. Qed.
Lemma gap_plays : (exists o, Out unlimited unlimited 64 1 AtClient gap_t o) /\ (exists i, In_ unlimited unlimited 0 0 AtClient gap_t i) /\
  (exists o, Out unlimited unlimited 0 0 AtServer gap_t o) /\ (exists i, In_ unlimited unlimited 64 1 AtServer gap_t i).
Proof. open_t. repeat split; eexists; first [fow|fir]. Qed.

(** ** The duties that are not about one lane *)
Definition gives_up (e : xev) : bool := match e with XDec _ (Abandon _ _) _ => true | _ => false end.
Lemma none_given_up r t : existsb gives_up t = false -> Final r t.
Proof.
  intros N t1 t2 id f j txt b E. exfalso.
  assert (Y : existsb gives_up t = true) by (apply existsb_exists; exists (XDec r (Abandon id f) j); split; [rewrite E; apply in_elt|reflexivity]).
  congruence.
Qed.
Lemma one_lane w t k n : (forall s, n <= s -> said w s t = []) ->
  forallb (fun s => (s =? k) || match said w s t with (_, UType 0) :: _ => false | _ => true end) (seq 0 n) = true -> OneControl w t.
Proof.
  intros Z B. assert (K : forall s, control_lane (said w s t) -> s = k).
  { intros s (x & rest & E). destruct (Nat.lt_ge_cases s n) as [L|G]; [|rewrite (Z s G) in E; discriminate].
    rewrite forallb_forall in B. specialize (B s ltac:(apply in_seq; lia)). rewrite E in B. rewrite orb_false_r in B. apply Nat.eqb_eq. exact B. }
  intros s1 s2 C1 C2. rewrite (K _ C1), (K _ C2). reflexivity.
Qed.
Ltac far := intros s G; do 12 (destruct s as [|s]; [lia|]); vm_compute; reflexivity.
Lemma good_one w : OneControl w good_t.
Proof. destruct w; [apply (one_lane _ _ 10 12)|apply (one_lane _ _ 11 12)]; first [far|vm_compute; reflexivity]. Qed.
Lemma gap_one w : OneControl w gap_t.
Proof. destruct w; [apply (one_lane _ _ 10 12)|apply (one_lane _ _ 11 12)]; first [far|vm_compute; reflexivity]. Qed.

(** ** The SETTINGS *)
Definition view_of (pairs : settings_list) : parameters := fun i => match values pairs i with x :: _ => Some x | [] => default_value i end.
Lemma applied pairs : (forall i x, In (i, x) pairs -> i = 1 \/ i = 7) ->
  process_settings (fun _ => False) default_value pairs (Applied (view_of pairs)).
Proof.
  intros H. apply install.
  - intros i x Y. destruct (H _ _ Y) as [-> | ->]; intros [P|[P|[P|[P|[]]]]]; discriminate P.
  - intros i. unfold view_of. split.
    + intros _. destruct (values pairs i); [reflexivity|left; reflexivity].
    + intros N. destruct (values pairs i) as [|x l] eqn:E; [reflexivity|exfalso]. apply N. left.
      destruct (H i x) as [-> | ->]; [apply values_in; rewrite E; left; reflexivity|left; reflexivity|right; right; left; reflexivity].
Qed.
Lemma sent pairs : NoDup (map fst pairs) -> (forall i x, In (i, x) pairs -> i = 1 \/ i = 7) -> send_settings pairs True.
Proof.
  intros N H. split; [exact N|]. split; [|right; exact I].
  intros i x Y. destruct (H _ _ Y) as [-> | ->]; intros [P|[P|[P|[P|[]]]]]; discriminate P.
Qed.
Ltac ids := intros i x Y; cbn in Y; repeat (destruct Y as [Y|Y]; [injection Y as <- <-; auto|]); destruct Y.
Ltac nodup := repeat constructor; cbn; intuition discriminate.
Ltac onc := eexists; eexists; split; vm_compute; reflexivity.
Ltac ann pp := exists pp, True; split; [onc|split; [apply sent; [nodup|ids]|split; first [left; reflexivity|right; split; reflexivity]]].
Ltac ado pp := exists pp, (fun _ => False), (view_of pp); split; [onc|split; [apply applied; ids|split; reflexivity]].

Theorem good_client_announces : AnnouncesBoth AtClient 10 good_t 0 0. Proof. ann (@nil (nat * nat)). Qed.
Theorem good_server_announces : AnnouncesBoth AtServer 11 good_t 64 1. Proof. ann good_pairs. Qed.
Theorem good_client_adopts : AdoptsBoth AtClient 11 good_t 64 1. Proof. ado good_pairs. Qed.
Theorem good_server_adopts : AdoptsBoth AtServer 10 good_t 0 0. Proof. ado (@nil (nat * nat)). Qed.
Theorem gap_client_announces : AnnouncesBoth AtClient 10 gap_t 0 0. Proof. ann (@nil (nat * nat)). Qed.
Theorem gap_server_announces : AnnouncesBoth AtServer 11 gap_t 64 0. Proof. ann cap_pairs. Qed.
Theorem gap_client_adopts : AdoptsBoth AtClient 11 gap_t 64 0. Proof. ado cap_pairs. Qed.
Theorem gap_server_adopts : AdoptsBoth AtServer 10 gap_t 0 0. Proof. ado (@nil (nat * nat)). Qed.

(** ** Nothing but static before the SETTINGS *)
Lemma good_split k x : nth_error good_t k = Some x -> good_t = firstn k good_t ++ x :: skipn (S k) good_t.
Proof.
  intros H. rewrite <- (firstn_skipn k good_t) at 1. f_equal.
  revert H. generalize good_t. induction k as [|k IH]; intros [|y l] H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - apply IH. exact H.
Qed.
Theorem good_client_early : EarlyStatic AtClient good_t.
Proof.
  rewrite (good_split 9 _ eq_refl). assert (O : exists o, Out unlimited unlimited 0 0 AtClient (firstn 9 good_t) o).
  { let l := eval vm_compute in (firstn 9 good_t) in change (exists o, Out unlimited unlimited 0 0 AtClient l o);
      change l with (snocs [] l). cbv beta iota zeta delta [snocs]. eexists. fow. }
  destruct O as [o O]. eapply (early_until _ _ _ _ _ _ _ 11 good_pairs O). onc.
Qed.
Theorem good_server_early : EarlyStatic AtServer good_t.
Proof.
  intros t1 t2 E _. destruct good_plays as (_ & _ & [o O] & _). rewrite E in O.
  destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o' O']. eauto.
Qed.

(** ** The verdicts *)
Theorem good_client_budgeted : H3Budgeted AtClient good_t 64 1 0 0.
Proof.
  destruct good_plays as ([o O] & [i I] & _). split; [eauto|]. split; [eauto|].
  split; [apply none_given_up; vm_compute; reflexivity|]. split; [apply good_one|].
  split; [exists 10; exact good_client_announces|]. split; [exists 11; exact good_client_adopts|exact good_client_early].
Qed.
Theorem good_server_budgeted : H3Budgeted AtServer good_t 0 0 64 1.
Proof.
  destruct good_plays as (_ & _ & [o O] & [i I]). split; [eauto|]. split; [eauto|].
  split; [apply none_given_up; vm_compute; reflexivity|]. split; [apply good_one|].
  split; [exists 11; exact good_server_announces|]. split; [exists 10; exact good_server_adopts|exact good_server_early].
Qed.

Theorem gap_client_conforms : H3Conforms AtClient gap_t 64 0.
Proof.
  destruct gap_plays as ([o O] & [i I] & _). split; [do 4 eexists; exact O|]. split; [do 4 eexists; exact I|].
  split; [apply none_given_up; vm_compute; reflexivity|]. split; [apply gap_one|].
  split; [exists 10; exact (announces_both _ _ _ _ _ gap_client_announces)|exists 11; exact (adopts_both _ _ _ _ _ gap_client_adopts)].
Qed.
Theorem gap_server_conforms : H3Conforms AtServer gap_t 0 64.
Proof.
  destruct gap_plays as (_ & _ & [o O] & [i I]). split; [do 4 eexists; exact O|]. split; [do 4 eexists; exact I|].
  split; [apply none_given_up; vm_compute; reflexivity|]. split; [apply gap_one|].
  split; [exists 11; exact (announces_both _ _ _ _ _ gap_server_announces)|exists 10; exact (adopts_both _ _ _ _ _ gap_server_adopts)].
Qed.

(** Whatever numbers are tried for the gap, the server's SETTINGS leave
    identifier 7 out, so the bound is 0, and the frame needs 1. *)
Definition after_insert : table :=
  let f t c := match apply_instruction t c with Some t' => t' | None => t end in f (f (start 64) (SetCapacity 64)) (Insert (v x31)).
Lemma nothing_zero p u s : HFQpackWire.parse_section p u 0 blk = Some s -> ric s <> 0.
Proof.
  intros P Z. assert (Q : HFQpackWire.parse_section unlimited (after_insert) 0 blk = Some sec1) by (vm_compute; reflexivity).
  pose proof (same_parse_zero _ _ _ _ _ _ _ _ P Q Z) as E. rewrite <- E in Z. discriminate Z.
Qed.
Lemma gap_heard sid pairs : on_control (heard AtClient sid gap_t) pairs -> pairs = cap_pairs.
Proof.
  intros (x0 & x1 & A & B). do 12 (destruct sid as [|sid]; [vm_compute in A, B; try discriminate A; try discriminate B; injection B as _ <-; reflexivity|]).
  vm_compute in A. discriminate A.
Qed.
Lemma gap_said sid pairs : on_control (said AtServer sid gap_t) pairs -> pairs = cap_pairs.
Proof.
  intros (x0 & x1 & A & B). do 12 (destruct sid as [|sid]; [vm_compute in A, B; try discriminate A; try discriminate B; injection B as _ <-; reflexivity|]).
  vm_compute in A. discriminate A.
Qed.
Lemma cap_zero n : announced_blocked cap_pairs n -> n = 0.
Proof. apply omitted_is_zero. cbn. intros [E|[]]. discriminate E. Qed.

Theorem gap_client_not_budgeted c b d e : ~ H3Budgeted AtClient gap_t c b d e.
Proof.
  intros ((p & q & o & O) & _ & _ & _ & _ & (sid & pairs & ext & view & C & P & _ & V) & _).
  rewrite (gap_heard _ _ C) in P.
  assert (b = 0) as -> by (apply cap_zero, (installed_blocked cap_pairs ext view); [nodup|exact P|exact V]).
  assert (E : gap_t = (firstn 13 gap_t ++ [XSay AtClient 0 head (UFrame (FHeaders blk)) (Some [v x31])]) ++ skipn 14 gap_t) by (vm_compute; reflexivity).
  rewrite E in O. destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o' O'].
  destruct (no_budget_no_block _ _ _ _ _ _ _ _ _ _ O') as (u & s & Ps & Z).
  - intros i x f Y. vm_compute in Y. repeat (destruct Y as [Y|Y]; [discriminate Y|]). exact Y.
  - exact (nothing_zero _ _ _ Ps Z).
Qed.
Theorem gap_server_not_budgeted c b d e : ~ H3Budgeted AtServer gap_t c b d e.
Proof.
  intros (_ & (p & q & i & I) & _ & _ & (sid & pairs & why & C & _ & _ & A) & _).
  rewrite (gap_said _ _ C) in A. rewrite (cap_zero _ A) in I.
  assert (E : gap_t = (firstn 15 gap_t ++ [XRead AtServer 0 head (UFrame (FHeaders blk))]) ++ skipn 16 gap_t) by (vm_compute; reflexivity).
  rewrite E in I. destruct (in_prefix _ _ _ _ _ _ _ _ I) as [i' I'].
  destruct (no_allowance_no_wait _ _ _ _ _ _ _ _ _ I') as (u & s & Ps & Z).
  - intros k x f Y. vm_compute in Y. repeat (destruct Y as [Y|Y]; [discriminate Y|]). exact Y.
  - exact (nothing_zero _ _ _ Ps Z).
Qed.

(** The old condition does not bound blocked streams by the SETTINGS. *)
Theorem old_condition_is_weaker : exists t st, XRun t st /\ H3Conforms AtClient t 64 0 /\ H3Conforms AtServer t 0 64 /\
  (forall c b d e, ~ H3Budgeted AtClient t c b d e) /\ (forall c b d e, ~ H3Budgeted AtServer t c b d e).
Proof.
  destruct gap_run as [st R]. exists gap_t, st. split; [exact R|]. split; [exact gap_client_conforms|]. split; [exact gap_server_conforms|].
  split; [exact gap_client_not_budgeted|exact gap_server_not_budgeted].
Qed.

(** ** Only the order (HFX129)
    [late_t] has the events of [good_t], with the same SETTINGS, the same
    octets and the same limits.  The client uses the table before it reads
    the SETTINGS that allow it, and reads them after.  Every duty of
    [H3Budgeted] holds with the same numbers but [EarlyStatic]; so that one
    does not follow from the rest. *)
Definition late_t : list xev := firstn 7 good_t ++ firstn 4 (skipn 10 good_t) ++ firstn 3 (skipn 7 good_t) ++ skipn 14 good_t.
Theorem late_run : exists s, XRun late_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.
Theorem late_same : Permutation good_t late_t.
Proof.
  assert (E : good_t = firstn 7 good_t ++ firstn 3 (skipn 7 good_t) ++ firstn 4 (skipn 10 good_t) ++ skipn 14 good_t) by (vm_compute; reflexivity).
  rewrite E at 1. unfold late_t. apply Permutation_app_head. rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.
Definition all_but_early (w : side) (t : list xev) (c b d e : nat) : Prop :=
  (exists p q o, Out p q c b w t o) /\ (exists p q i, In_ p q d e w t i) /\ Final w t /\ OneControl w t /\
  (exists sid, AnnouncesBoth w sid t d e) /\ (exists sid, AdoptsBoth w sid t c b).
Theorem budgeted_split w t c b d e : H3Budgeted w t c b d e <-> all_but_early w t c b d e /\ EarlyStatic w t.
Proof. unfold H3Budgeted, all_but_early. tauto. Qed.
Lemma late_plays : (exists o, Out unlimited unlimited 64 1 AtClient late_t o) /\ (exists i, In_ unlimited unlimited 0 0 AtClient late_t i) /\
  (exists o, Out unlimited unlimited 0 0 AtServer late_t o) /\ (exists i, In_ unlimited unlimited 64 1 AtServer late_t i).
Proof. let l := eval vm_compute in late_t in change late_t with (snocs [] l). cbv beta iota zeta delta [snocs]. repeat split; eexists; first [fow|fir]. Qed.
Lemma late_one w : OneControl w late_t.
Proof. destruct w; [apply (one_lane _ _ 10 12)|apply (one_lane _ _ 11 12)]; first [far|vm_compute; reflexivity]. Qed.
Lemma late_client_announces : AnnouncesBoth AtClient 10 late_t 0 0. Proof. ann (@nil (nat * nat)). Qed.
Lemma late_server_announces : AnnouncesBoth AtServer 11 late_t 64 1. Proof. ann good_pairs. Qed.
Lemma late_client_adopts : AdoptsBoth AtClient 11 late_t 64 1. Proof. ado good_pairs. Qed.
Lemma late_server_adopts : AdoptsBoth AtServer 10 late_t 0 0. Proof. ado (@nil (nat * nat)). Qed.
Theorem late_client_rest : all_but_early AtClient late_t 64 1 0 0.
Proof.
  destruct late_plays as ([o O] & [i I] & _). split; [eauto|]. split; [eauto|]. split; [apply none_given_up; vm_compute; reflexivity|]. split; [apply late_one|].
  split; [exists 10; exact late_client_announces|exists 11; exact late_client_adopts].
Qed.
Theorem late_server_budgeted : H3Budgeted AtServer late_t 0 0 64 1.
Proof.
  destruct late_plays as (_ & _ & [o O] & [i I]). apply budgeted_split. split.
  - split; [eauto|]. split; [eauto|]. split; [apply none_given_up; vm_compute; reflexivity|]. split; [apply late_one|]. split; [exists 11; exact late_server_announces|exists 10; exact late_server_adopts].
  - intros t1 t2 E _. rewrite E in O. destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o' O']. eauto.
Qed.
Theorem late_client_not_early : ~ EarlyStatic AtClient late_t.
Proof.
  intros S. destruct (S (firstn 10 late_t ++ [XSay AtClient 0 head (UFrame (FHeaders blk)) (Some [v x31])]) (skipn 11 late_t)) as (p & q & o & O).
  - vm_compute. reflexivity.
  - intros sid pairs (x0 & x1 & A & B). do 12 (destruct sid as [|sid]; [vm_compute in A, B; discriminate A || discriminate B|]). vm_compute in A. discriminate A.
  - destruct (no_budget_no_block _ _ _ _ _ _ _ _ _ _ O) as (u & s & Ps & Z).
    + intros i x f Y. vm_compute in Y. repeat (destruct Y as [Y|Y]; [discriminate Y|]). exact Y.
    + exact (nothing_zero _ _ _ Ps Z).
Qed.
Theorem early_static_needed : exists t t' st st', XRun t st /\ XRun t' st' /\ Permutation t t' /\
  H3Budgeted AtServer t 0 0 64 1 /\ H3Budgeted AtServer t' 0 0 64 1 /\
  all_but_early AtClient t 64 1 0 0 /\ all_but_early AtClient t' 64 1 0 0 /\ EarlyStatic AtClient t /\ ~ EarlyStatic AtClient t'.
Proof.
  destruct good_run as [st R]. destruct late_run as [st' R']. exists good_t, late_t, st, st'. split; [exact R|]. split; [exact R'|]. split; [exact late_same|]. split; [exact good_server_budgeted|]. split; [exact late_server_budgeted|].
  split; [exact (proj1 (proj1 (budgeted_split _ _ _ _ _ _) good_client_budgeted))|]. split; [exact late_client_rest|]. split; [exact good_client_early|exact late_client_not_early].
Qed.
