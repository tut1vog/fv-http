(** The frames that the two HTTP/2 programs exchange with each other, and
    what each of them does to the watch at either end.

    A program of [RefH2Run] says six kinds of frames, the [note]s.
    [effects] gives, for a note that [observe] passes in either direction,
    the new state field by field. [replay] reads a list of notes as the
    receiver does: the state of the header table and the units of the
    messages, in order. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2Run RefH2Safe.
From FvHttp Require HFH2Envelope HFH2ControlSync HFH2DebtHistory HFH2StateFlow HFH2FlowHistory HFHpack HFH2Compression.
Import ListNotations.
Module F := HFH2StateFlow.
Module C := HFH2ControlSync.

Inductive note :=
| Hello                                      (* the first SETTINGS *)
| Got                                        (* its acknowledgement *)
| Give (i : nat) (n : Z)                     (* WINDOW_UPDATE *)
| Top (i : nat) (fin : bool) (pl : bytes)    (* HEADERS, the whole block *)
| Bulk (i : nat) (fin : bool) (d : bytes)    (* DATA *)
| Bye (l n : Z).                             (* GOAWAY *)
Definition put who (x : note) : out :=
  match x with
  | Hello => settings_frame who
  | Got => (4,1,0,[])%Z
  | Give i n => (8,0,Z.of_nat i,put32 n)%Z
  | Top i fin pl => (1,if fin then 5 else 4,Z.of_nat i,pl)%Z
  | Bulk i fin d => (0,if fin then 1 else 0,Z.of_nat i,d)%Z
  | Bye l n => (7,0,0,put32 l ++ put32 n)%Z end.
Definition top_of (f : out) := let '(ty,fl,i,pl) := f in head_of ty fl i pl.
Definition load_of (f : out) : bytes := snd f.
Definition stream i := 0 < i /\ (Z.of_nat i < 2147483648)%Z.
Definition fine x : Prop :=
  match x with
  | Hello | Got => True
  | Give i n => (0 < n <= 16384)%Z /\ (Z.of_nat i < 2147483648)%Z
  | Top i _ pl => stream i /\ (Z.of_nat (length pl) <= 16384)%Z
  | Bulk i _ d => stream i /\ (Z.of_nat (length d) <= 16384)%Z /\ d <> []
  | Bye l n => (0 <= l < 2147483648)%Z /\ (0 <= n < 2147483648)%Z end.
Definition octets who (xs : list note) : bytes := flat_map (fun x => octets_of (put who x)) xs.

Lemma put_reads who x r : fine x -> E.extract 16384 (octets_of (put who x) ++ r) = E.Packet (top_of (put who x)) (load_of (put who x)) r /\
  E.check 16384 (top_of (put who x)) = None /\ E.size (top_of (put who x)) = Z.of_nat (length (load_of (put who x))) /\
  forall app w, say_frames (length (octets_of (put who x))) who app (octets_of (put who x)) w = observe who app Local (top_of (put who x)) (load_of (put who x)) w.
Proof.
  intros H. assert (K : let '(ty,fl,i,pl) := put who x in (0 <= ty < 256)%Z /\ (0 <= fl < 256)%Z /\ (0 <= i < 2147483648)%Z /\ (Z.of_nat (length pl) <= 16384)%Z /\
    Z.land fl (E.mask ty) = fl /\ E.check 16384 (head_of ty fl i pl) = None).
  { destruct x as [| |i n|i fin pl|i fin d|l n]; cbn [put fine] in *.
    - destruct who; cbn; repeat split; (reflexivity || lia).
    - cbn. repeat split; (reflexivity || lia).
    - repeat split; try lia; try reflexivity. cbn. lia.
    - destruct H as [[A B] L]. repeat split; try lia; try (now destruct fin); try (destruct fin; lia). apply frame_fine; [lia..|]. destruct fin; cbn; auto.
    - destruct H as [[A B] [L _]]. repeat split; try lia; try (now destruct fin); try (destruct fin; lia). apply frame_fine; [lia..|]. destruct fin; cbn; auto.
    - repeat split; (reflexivity || (cbn; lia)). }
  destruct (put who x) as [[[ty fl] i] pl]. destruct K as (A & B & I & L & M & Q). cbn [top_of load_of snd octets_of].
  split; [exact (proj1 (frame_read ty fl i pl r A B I L M Q))|]. split; [exact Q|]. split; [reflexivity|]. intros app w. now apply said_one.
Qed.

(** ** Reading notes *)
Fixpoint replay (c : HFHpack.context) (xs : list note) : option (HFHpack.context * list (nat * unit_event)) :=
  match xs with
  | [] => Some (c,[])
  | Got :: l => replay (HFHpack.acknowledge c 4096) l
  | Top i fin pl :: l =>
      match HFHpack.decode lim c pl with
      | Some (c',fs) => option_map (fun p => (fst p,(i,Fields (HFH2Frames.Headers fin) fs) :: snd p)) (replay c' l)
      | None => None end
  | Bulk i fin d :: l => option_map (fun p => (fst p,(i,Payload fin d (length d)) :: snd p)) (replay c l)
  | _ :: l => replay c l end.
Lemma replay_app xs : forall c c1 e1 ys c2 e2, replay c xs = Some (c1,e1) -> replay c1 ys = Some (c2,e2) -> replay c (xs ++ ys) = Some (c2,e1 ++ e2).
Proof.
  induction xs as [|x xs IH]; intros c c1 e1 ys c2 e2 A B; cbn [replay Datatypes.app] in *; [injection A as <- <-; exact B|].
  destruct x as [| |i n|i fin pl|i fin d|l n]; try (eapply IH; eassumption).
  - destruct (HFHpack.decode _ _ _) as [[c' fs]|]; [|discriminate]. destruct (replay c' xs) as [[c3 e3]|] eqn:R; [|discriminate]. injection A as <- <-. now rewrite (IH _ _ _ _ _ _ R B).
  - destruct (replay c xs) as [[c3 e3]|] eqn:R; [|discriminate]. injection A as <- <-. now rewrite (IH _ _ _ _ _ _ R B).
Qed.
Lemma replay_first x xs c c2 e : replay c (x :: xs) = Some (c2,e) -> exists c1 e1 e2, replay c [x] = Some (c1,e1) /\ replay c1 xs = Some (c2,e2) /\ e = e1 ++ e2.
Proof.
  destruct x as [| |i n|i fin pl|i fin d|l n]; cbn [replay]; try (intros H; do 3 eexists; split; [reflexivity|]; split; [exact H|reflexivity]).
  - destruct (HFHpack.decode _ _ _) as [[c' fs]|]; [|discriminate]. destruct (replay c' xs) as [[c3 e3]|] eqn:R; [|discriminate]. intros [= <- <-]. cbn. do 3 eexists. split; [reflexivity|]. split; [exact R|reflexivity].
  - destruct (replay c xs) as [[c3 e3]|] eqn:R; [|discriminate]. intros [= <- <-]. cbn. do 3 eexists. split; [reflexivity|]. split; [exact R|reflexivity].
Qed.

(** ** Flow control, exactly *)
Definition win (s : D.sender) i := if i =? 0 then F.total (D.window s) else F.credit (D.window s) i.
(** No window has ever been negative, and every stream starts at 65535. *)
Definition even_flow (s : D.sender) := D.setting s = 65535%Z /\ (0 <= F.total (D.window s))%Z /\ forall i, D.mark s i = false /\ (0 <= F.credit (D.window s) i)%Z.
Record flowed d x (new : bool) (s u : D.sender) : Prop := {
  fw_even : even_flow s -> even_flow u;
  fw_used : D.used u = match x with Top i _ _ => if new then i :: D.used s else D.used s | _ => D.used s end;
  fw_sending : forall j, In j (D.sending u) -> In j (D.sending s) \/ new = true /\ exists fin pl, x = Top j fin pl;
  fw_kept : forall j, In j (D.sending s) -> (d = Local -> match x with Top i true _ | Bulk i true _ => i <> j | _ => True end) -> In j (D.sending u);
  fw_ended : d = Local -> match x with Top i true _ | Bulk i true _ => ~ In i (D.sending u) | _ => True end;
  fw_new : match x with Top i fin _ => new = true -> d = Local /\ fin = true \/ In i (D.sending u) /\ (even_flow s -> i <> 0 -> win u i = 65535%Z) | _ => True end;
  fw_win : forall j, j = 0 \/ In j (D.sending u) -> (new = true -> match x with Top i _ _ => i <> j | _ => True end) -> win u j = (win s j + match d,x with
      | Local, Bulk i _ dt => if Nat.eqb j 0 || Nat.eqb j i then - Z.of_nat (length dt) else 0
      | Remote, Give i n => if Nat.eqb j i then n else 0
      | _,_ => 0 end)%Z }.
Lemma same_flow d x s : (match x with Hello | Got | Bye _ _ => True | Give _ _ => d = Local | Bulk _ _ _ => d = Remote | Top _ _ _ => d = Remote end) -> flowed d x false s s.
Proof.
  intros H. constructor; auto; try discriminate.
  - destruct x; reflexivity.
  - intros ->. destruct x as [| |i n|i [|] pl|i [|] dt|l n]; try exact I; discriminate H.
  - destruct x; try exact I. discriminate.
  - intros j _ _. destruct d, x; try discriminate H; lia.
Qed.
Lemma eta_flow s : D.Sender (D.sending s) (D.used s) (D.window s) (D.setting s) (D.mark s) = s.
Proof. now destruct s. Qed.
Lemma flag_5 n i (fin : bool) : E.flag (E.Header n 1 (if fin then 5 else 4) i) 0 = fin.
Proof. now destruct fin. Qed.
Lemma flag_1 n i (fin : bool) : E.flag (E.Header n 0 (if fin then 1 else 0) i) 0 = fin.
Proof. now destruct fin. Qed.
Definition opened_flow s i := D.Sender (i :: D.sending s) (i :: D.used s) (F.put (D.window s) i (D.setting s)) (D.setting s) (fun j => if Nat.eqb j i then false else D.mark s j).
Lemma put_win s i j : win (opened_flow s i) j = if j =? 0 then F.total (D.window s) else if j =? i then D.setting s else F.credit (D.window s) j.
Proof. reflexivity. Qed.
Lemma opened_even s i : even_flow s -> even_flow (opened_flow s i).
Proof.
  intros (A & T & B). split; [exact A|]. split; [exact T|]. intros j. destruct (B j) as [B1 B2]. cbn. destruct (j =? i); [split; [reflexivity|rewrite A; lia]|auto].
Qed.
Lemma top_flow d s i (fin new : bool) pl u : i <> 0 ->
  D.run s ((if new then [D.Opens i] else []) ++ [D.Frame (way d) (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) pl]) = D.Fine u -> flowed d (Top i fin pl) new s u.
Proof.
  intros N R.
  assert (One : forall s u, D.run s [D.Frame (way d) (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) pl] = D.Fine u ->
    u = match d with Local => if fin then D.Sender (D.without i (D.sending s)) (D.used s) (D.window s) (D.setting s) (D.mark s) else s | Remote => s end).
  { clear. intros s u. cbn [D.run D.one_item]. unfold D.closes, head_of. cbn [E.kind E.sid Z.eqb Pos.eqb]. destruct d; cbn [way andb orb].
    - rewrite flag_5. destruct fin; [rewrite Nat2Z.id; now intros [= <-]|]. unfold D.observed. cbn [E.kind Z.eqb D.audit]. rewrite eta_flow. now intros [= <-].
    - unfold D.observed. cbn [E.kind Z.eqb Pos.eqb andb D.audit]. rewrite eta_flow. now intros [= <-]. }
  destruct new; cbn [Datatypes.app] in R.
  - cbn [D.run] in R. destruct (D.one_item s (D.Opens i)) as [v| | |] eqn:O; try discriminate. cbn [D.one_item] in O. destruct (_ || _); [discriminate|]. injection O as <-.
    apply One in R. fold (opened_flow s i) in R.
    assert (Cs : (d = Local /\ fin = true /\ u = D.Sender (D.without i (D.sending (opened_flow s i))) (D.used (opened_flow s i)) (D.window (opened_flow s i)) (D.setting (opened_flow s i)) (D.mark (opened_flow s i))) \/
      ((d = Remote \/ fin = false) /\ u = opened_flow s i)) by (destruct d, fin; auto).
    assert (W : win u = win (opened_flow s i)) by (destruct Cs as [(_ & _ & ->)|[_ ->]]; reflexivity).
    assert (Ev : even_flow s -> even_flow u) by (intros A; apply (opened_even _ i) in A; destruct Cs as [(_ & _ & ->)|[_ ->]]; exact A).
    constructor.
    + exact Ev.
    + destruct Cs as [(_ & _ & ->)|[_ ->]]; reflexivity.
    + intros j J. assert (J' : In j (i :: D.sending s)) by (destruct Cs as [(_ & _ & ->)|[_ ->]]; [apply without_in in J; tauto|exact J]).
      destruct J' as [<-|J']; [right; eauto|now left].
    + intros j J K. destruct Cs as [(-> & -> & ->)|[_ ->]]; [|now right]. apply without_in. split; [now right|]. intros ->. now apply K.
    + intros ->. destruct fin; [|exact I]. destruct Cs as [(_ & _ & ->)|[[X|X] _]]; try discriminate. intros J. apply without_in in J. tauto.
    + intros _. destruct Cs as [(-> & -> & _)|[_ ->]]; [now left|right]. split; [now left|]. intros A Z0. rewrite put_win, (proj2 (Nat.eqb_neq _ _) Z0), Nat.eqb_refl. apply A.
    + intros j _ K. rewrite W, put_win. specialize (K eq_refl). unfold win. destruct (j =? 0) eqn:J0; [destruct d; lia|]. rewrite (proj2 (Nat.eqb_neq j i)) by congruence. destruct d; lia.
  - apply One in R.
    assert (Cs : (d = Local /\ fin = true /\ u = D.Sender (D.without i (D.sending s)) (D.used s) (D.window s) (D.setting s) (D.mark s)) \/ ((d = Remote \/ fin = false) /\ u = s)) by (destruct d, fin; auto).
    assert (W : win u = win s) by (destruct Cs as [(_ & _ & ->)|[_ ->]]; reflexivity).
    constructor.
    + intros A. destruct Cs as [(_ & _ & ->)|[_ ->]]; exact A.
    + destruct Cs as [(_ & _ & ->)|[_ ->]]; reflexivity.
    + intros j J. left. destruct Cs as [(_ & _ & ->)|[_ ->]]; [apply without_in in J; tauto|exact J].
    + intros j J K. destruct Cs as [(-> & -> & ->)|[_ ->]]; [|exact J]. apply without_in. split; [exact J|]. intros ->. now apply K.
    + intros ->. destruct fin; [|exact I]. destruct Cs as [(_ & _ & ->)|[[X|X] _]]; try discriminate. intros J. apply without_in in J. tauto.
    + discriminate.
    + intros j _ _. rewrite W. destruct d; lia.
Qed.
Lemma bulk_flow d s i (fin : bool) pl u : stream i -> D.run s [D.Frame (way d) (head_of 0 (if fin then 1 else 0) (Z.of_nat i) pl) pl] = D.Fine u -> flowed d (Bulk i fin pl) false s u.
Proof.
  intros [N _] R. destruct d; cbn [way] in R.
  2: { cbn [D.run D.one_item] in R. unfold D.closes, head_of, D.observed in R. cbn [E.kind Z.eqb orb andb D.audit] in R. rewrite eta_flow in R. injection R as <-. now apply same_flow. }
  cbn [D.run D.one_item] in R. unfold D.closes, head_of in R. cbn [E.kind E.sid Z.eqb andb orb] in R. unfold D.observed in R. cbn [E.kind E.sid Z.eqb] in R. rewrite Nat2Z.id, flag_1 in R.
  cbn [D.audit] in R. destruct (negb (D.mark s i) && D.stepb _ _ _ _) eqn:S; [|discriminate]. cbn [D.after D.finishes] in R. injection R as R.
  apply andb_true_iff in S as [_ S]. cbn [D.stepb] in S. rewrite !andb_true_iff, orb_true_iff, andb_true_iff, !Z.leb_le in S. destruct S as [_ S].
  assert (W : forall j, win u j = (win s j + if Nat.eqb j 0 || Nat.eqb j i then - Z.of_nat (length pl) else 0)%Z).
  { intros j. rewrite <- R. unfold win. cbn [D.window F.debit F.total F.credit F.put]. destruct (j =? 0); cbn [orb]; [lia|]. destruct (j =? i) eqn:Q; [apply Nat.eqb_eq in Q; subst j|]; lia. }
  constructor.
  - intros (A & T & B). rewrite <- R. split; [exact A|]. cbn [D.window F.debit F.total F.credit F.put D.mark]. split; [destruct S as [S|[S _]]; [destruct pl; [cbn; lia|discriminate]|lia]|].
    assert (P : forall j, (0 <= if Nat.eqb j i then F.credit (D.window s) i - Z.of_nat (length pl) else F.credit (D.window s) j)%Z).
    { intros j. destruct (j =? i); [|apply B]. destruct (B i) as [_ Bi]. destruct S as [S|[_ S]]; [destruct pl; [cbn; lia|discriminate]|lia]. }
    intros j. split; [|apply P]. unfold D.track, D.owes. rewrite (proj1 (B j)), andb_false_r, orb_false_r. apply Z.ltb_ge. exact (P j).
  - rewrite <- R. reflexivity.
  - intros j J. left. rewrite <- R in J. cbn [D.sending] in J. destruct fin; [apply without_in in J; tauto|exact J].
  - intros j J K. specialize (K eq_refl). rewrite <- R. cbn [D.sending]. destruct fin; [apply without_in; auto|exact J].
  - intros _. destruct fin; [|exact I]. rewrite <- R. cbn [D.sending]. intros J. apply without_in in J. tauto.
  - exact I.
  - intros j _ _. apply W.
Qed.

Lemma still_flow s h pl : (E.kind h =? 0)%Z = false -> (E.kind h =? 1)%Z = false -> (E.kind h =? 3)%Z = false -> D.run s [D.Frame D.Out h pl] = D.Fine s.
Proof. intros A B K. cbn [D.run D.one_item]. unfold D.closes, D.observed. rewrite A, B, K. cbn [andb orb D.audit]. now rewrite eta_flow. Qed.
Lemma quiet_in s who x : x = Hello \/ x = Got \/ (exists l n, x = Bye l n) -> D.run s [D.Frame D.In_ (top_of (put who x)) (load_of (put who x))] = D.Fine s.
Proof.
  intros H. assert (Q : D.closes D.In_ (top_of (put who x)) = false /\ D.observed D.In_ (top_of (put who x)) (load_of (put who x)) = []).
  { destruct H as [->|[->|(l & n & ->)]]; [destruct who|..]; split; reflexivity. }
  destruct Q as [Q1 Q2]. cbn [D.run D.one_item]. rewrite Q1, Q2. cbn [D.audit]. now rewrite eta_flow.
Qed.
Lemma give_observed i n : (0 < n <= 16384)%Z -> (Z.of_nat i < 2147483648)%Z -> D.observed D.In_ (head_of 8 0 (Z.of_nat i) (put32 n)) (put32 n) = [HFH2FlowHistory.Increase i n].
Proof.
  intros N I. unfold D.observed, head_of. cbn [E.kind E.sid Z.eqb Pos.eqb]. rewrite Nat2Z.id. change (match put32 n with [a;b;c;d] => _ | _ => _ end) with [HFH2FlowHistory.Increase i (credit_of (put32 n))].
  now rewrite put32_read by lia.
Qed.
(** A credit is taken if it fits. *)
Lemma give_flow s i n : fine (Give i n) -> (i = 0 \/ In i (D.sending s) -> (win s i + n <= 2147483647)%Z) ->
  exists u, D.run s [D.Frame D.In_ (head_of 8 0 (Z.of_nat i) (put32 n)) (put32 n)] = D.Fine u /\ keeps Remote (head_of 8 0 (Z.of_nat i) (put32 n)) s u = true /\ flowed Remote (Give i n) false s u.
Proof.
  intros [N I] Fit. cbn [D.run D.one_item]. change (D.closes D.In_ (head_of 8 0 (Z.of_nat i) (put32 n))) with false. rewrite give_observed by assumption.
  assert (Lv : D.live_or_connection (D.sending s) i = true <-> i = 0 \/ In i (D.sending s)) by (unfold D.live_or_connection; rewrite orb_true_iff, Nat.eqb_eq, live_true; reflexivity).
  assert (Up : i = 0 \/ In i (D.sending s) -> D.stepb (D.sending s) (D.window s) (D.setting s) (HFH2FlowHistory.Increase i n) = true).
  { intros L. cbn [D.stepb]. rewrite (proj2 Lv L), (proj2 (Z.leb_le 1 n)), (proj2 (Z.leb_le n max_window)) by (cbv [max_window] in *; lia). cbn [andb]. apply Z.leb_le. exact (Fit L). }
  assert (Sp : D.spoils (D.window s) (D.sending s) (HFH2FlowHistory.Increase i n) = false).
  { cbn [D.spoils]. destruct i as [|i]; [reflexivity|]. destruct (existsb _ _) eqn:L; [|reflexivity]. apply live_true in L. cbn [andb].
    specialize (Fit (or_intror L)). unfold win in Fit. cbn [Nat.eqb] in Fit. unfold F.apply_update. rewrite (proj2 (Z.eqb_neq n 0)) by lia. cbn [Nat.eqb].
    rewrite (proj2 (Z.ltb_ge _ _)) by (cbv [max_window]; lia). reflexivity. }
  rewrite Sp. cbn [filter D.relevant]. destruct (D.live_or_connection (D.sending s) i) eqn:L.
  - pose proof (proj1 Lv eq_refl) as L'. cbn [D.audit]. rewrite (Up L'). cbn [andb D.after]. eexists. split; [reflexivity|]. cbn [D.sending].
    split; [unfold keeps; cbn [D.sending]; destruct (existsb _ (D.sending s)); cbn [negb]; rewrite ?orb_true_r; reflexivity|].
    assert (W : forall j, win s j = win s j) by reflexivity.
    constructor; cbn [D.used D.sending]; auto; try discriminate.
    + intros (A & T & B). split; [exact A|]. assert (P : forall j, (0 <= F.credit (if Nat.eqb i 0 then F.Windows (F.total (D.window s) + n) (F.credit (D.window s)) else F.put (D.window s) i (F.credit (D.window s) i + n)) j)%Z).
      { intros j. destruct (i =? 0); cbn [F.put F.credit]; [apply B|]. destruct (j =? i); [|apply B]. pose proof (proj2 (B i)). lia. }
      cbn [D.window D.mark]. split; [destruct (i =? 0); cbn [F.put F.total]; lia|]. intros j. split; [|apply P]. unfold D.track, D.owes. rewrite (proj1 (B j)), andb_false_r, orb_false_r. apply Z.ltb_ge. apply P.
    + intros j _ _. unfold win. cbn [D.window]. destruct (Nat.eqb_spec i 0) as [->|I0].
      * cbn [F.total F.credit]. destruct (Nat.eqb_spec j 0); lia.
      * cbn [F.put F.total F.credit]. destruct (Nat.eqb_spec j 0) as [->|J0]; [rewrite (proj2 (Nat.eqb_neq 0 i)) by congruence; lia|]. destruct (Nat.eqb_spec j i) as [->|]; lia.
  - cbn [D.audit]. rewrite eta_flow. exists s. split; [reflexivity|]. split; [unfold keeps; destruct (existsb _ _); cbn [negb]; rewrite ?orb_true_r; reflexivity|].
    constructor; auto; try discriminate. intros j K _. destruct (Nat.eqb_spec j i) as [->|]; [apply Lv in K; congruence|lia].
Qed.

(** ** One note at one end *)
Definition ctx d w := match d with Local => w_out w | Remote => w_in w end.
Definition flip d := match d with Local => Remote | Remote => Local end.
Definition params who : list parameter := match who with Client => [(2,0)]%Z | Server => [] end.
(** What the programs' settings come to. *)
Definition terms who : settings := match apply_all who HFH2ControlSettings.initial (params who) with Applied t => t | _ => HFH2ControlSettings.initial end.
Lemma terms_ok who : apply_all who HFH2ControlSettings.initial (params who) = Applied (terms who) /\ HFH2Compression.limit (peer (terms who)) = 4096%N /\
  concurrent (peer (terms who)) = None /\ parameters (load_of (put who Hello)) = Some (params who).
Proof. destruct who; repeat split. Qed.
Definition moved who d i op w w' := exists t, advance who (view (streams_of w) i) d op = Some t /\ streams_of w' = write (streams_of w) i t /\ stream i.
Definition fresh_top x w := match x with Top i _ _ => idle (streams_of w) i | _ => false end.
Definition back i (fin : bool) (d : bytes) := Refill 0 (Z.of_nat (length d)) :: if fin then [] else [Refill i (Z.of_nat (length d))].
Record effect who d x w w' : Prop := {
  ef_ctx : exists ev, replay (ctx d w) [x] = Some (ctx d w',ev) /\ half d (w_seen w') = half d (w_seen w) ++ ev;
  ef_other : ctx (flip d) w' = ctx (flip d) w /\ half (flip d) (w_seen w') = half (flip d) (w_seen w);
  ef_part : w_part_in w' = None /\ w_part_out w' = None;
  ef_ctl : match d,x with
    | Remote, Hello => w_ctl w' = C.adopt (w_ctl w) (terms (other who))
    | Remote, Got => exists v vs, C.awaiting (w_ctl w) = v :: vs /\ w_ctl w' = C.confirm (w_ctl w) v vs
    | _,_ => w_ctl w' = w_ctl w end;
  ef_due : match d,x with
    | Local, Got => exists k, w_due w = AckSettings k :: w_due w'
    | Local, Give i n => w_due w = Refill i n :: w_due w'
    | Remote, Hello => w_due w' = w_due w ++ [AckSettings 4096]
    | Remote, Bulk i fin dt => w_due w' = w_due w ++ back i fin dt
    | _,_ => w_due w' = w_due w end;
  ef_flow : flowed d x (fresh_top x w) (w_flow w) (w_flow w');
  ef_book : match x with
    | Top i fin _ => moved who d i (Headers fin) w w'
    | Bulk i fin _ => moved who d i (Data fin) w w'
    | _ => (forall j, view (streams_of w') j = view (streams_of w) j) /\ seen (streams_of w') = seen (streams_of w) end;
  ef_received : (forall l n, x <> Bye l n) -> received (w_snap w') = received (w_snap w) }.

Lemma half_snoc d d' i e os : half d (os ++ [Frame d' i e]) = half d os ++ if same_way d d' then [(i,e)] else [].
Proof. unfold half. rewrite flat_map_app. f_equal. now destruct d, d'. Qed.
Lemma half_quiet d os o : (forall d i e, o <> Frame d i e) -> half d (os ++ [o]) = half d os.
Proof. intros N. unfold half. rewrite flat_map_app. destruct o as [d' i e| | |]; [now destruct (N d' i e)|..]; destruct d; apply app_nil_r. Qed.
Lemma padded_no n ty fl i : In fl [0;1;4;5]%Z -> E.padded (E.Header n ty fl i) = false /\ E.has_priority (E.Header n ty fl i) = false.
Proof. intros [<-|[<-|[<-|[<-|[]]]]]; split; reflexivity. Qed.
(** A message frame. *)
Lemma message_effect who app d x i e op h pl w w' f c' : observe who app d h pl w = Some w' ->
  w_part_in w = None -> w_part_out w = None -> h = top_of (put who x) -> pl = load_of (put who x) ->
  (x = match e with Fields (HFH2Frames.Headers fin) _ => Top i fin pl | Payload fin dt _ => Bulk i fin dt | _ => Hello end) ->
  E.kind h <> 4%Z -> E.kind h <> 6%Z -> E.kind h <> 8%Z -> E.to_block true h pl = inr f ->
  HFH2Frames.step (HFHpack.decode lim) true (ctx d w) None f = Advanced c' None (Some (i,e)) -> message_op e = Some op ->
  replay (ctx d w) [x] = Some (c',[(i,e)]) ->
  (match e with Payload fin dt _ => refills h = back i fin dt | _ => refills h = [] end) ->
  (forall u, D.run (w_flow w) (opens h (streams_of w) ++ [D.Frame (way d) h pl]) = D.Fine u -> flowed d x (fresh_top x w) (w_flow w) u) ->
  effect who d x w w'.
Proof.
  intros O Pi Po Eh Ep Ex K4 K6 K8 B S Op R Rf Fl. apply observed in O. destruct O as [_ (f' & c & item & os & B' & S' & T & Se & Sn & G & _) Pp Fw _].
  rewrite B in B'. injection B' as <-. assert (Pt : match d with Local => w_part_out w | Remote => w_part_in w end = None) by (now destruct d). rewrite Pt in S'. fold (ctx d w) in S'. rewrite S in S'.
  injection S' as <- Pn <-. assert (Os : os = [Frame d i e]) by (unfold seen_as in Se; destruct e as [[?|?] ?|? ? ?|]; try discriminate; now injection Se as <-). subst os.
  cbn [goes go] in G. rewrite Op in G. destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _) as [n|] eqn:Bm; [|discriminate]. injection G as G.
  unfold settle in T. rewrite (proj2 (Z.eqb_neq _ _) K4), (proj2 (Z.eqb_neq _ _) K6), (proj2 (Z.eqb_neq _ _) K8) in T. cbn [andb] in T.
  destruct (match d with Local => C.started _ | Remote => C.received _ end); [|discriminate]. injection T as T1 T2 T3 T4.
  destruct (book_range _ _ _ _ _ _ Bm) as (R1 & R2 & t & A & Et).
  constructor.
  - exists [(i,e)]. split; [rewrite R; do 2 f_equal; destruct d; cbn [ctx]; congruence|]. rewrite Sn, half_snoc. now destruct d.
  - split; [destruct d; cbn [ctx flip]; congruence|]. rewrite Sn, half_snoc. destruct d; apply app_nil_r.
  - destruct d; split; congruence.
  - rewrite Ex. destruct d, e as [[?|?] ?|? ? ?|]; try discriminate; congruence.
  - rewrite Ex. destruct e as [[?|?] ?|? ? ?|]; try discriminate; destruct d; cbn [remote] in T4; rewrite ?Rf, ?app_nil_r in T4; congruence.
  - apply Fl. exact Fw.
  - assert (M : moved who d i op w w') by (exists t; split; [exact A|]; split; [unfold streams_of at 1; rewrite <- G; exact Et|split; assumption]).
    rewrite Ex. destruct e as [[?|?] ?|? ? ?|]; try discriminate; injection Op as <-; exact M.
  - intros _. now rewrite <- G.
Qed.
Lemma opens_no h b : E.kind h <> 1%Z -> opens h b = [].
Proof. intros K. unfold opens. now rewrite (proj2 (Z.eqb_neq _ _) K). Qed.
Lemma top_effect who app d i fin pl w w' : let x := Top i fin pl in fine x -> w_part_in w = None -> w_part_out w = None ->
  observe who app d (top_of (put who x)) pl w = Some w' -> effect who d x w w'.
Proof.
  intros x H Pi Po O. pose proof H as [[R0 R1] L]. set (h := top_of (put who x)) in *.
  assert (B : E.to_block true h pl = inr (HFH2Frames.First i (HFH2Frames.Headers fin) true pl)).
  { unfold h, x. cbn [put top_of head_of E.to_block E.kind E.sid Z.eqb Pos.eqb]. unfold head_of, E.to_block. cbn [E.kind E.sid]. rewrite Nat2Z.id. destruct fin; reflexivity. }
  destruct (HFHpack.decode lim (ctx d w) pl) as [[c fs]|] eqn:Dc.
  - eapply (message_effect who app d x i (Fields (HFH2Frames.Headers fin) fs) (Headers fin) h pl w w' _ c); try eassumption; try reflexivity; try discriminate.
    + cbn [HFH2Frames.step]. destruct i as [|i]; [lia|]. unfold HFH2Frames.block. now rewrite Dc.
    + unfold x. cbn [replay]. now rewrite Dc.
    + intros u Fw. unfold fresh_top, x. unfold opens in Fw. change (E.kind h =? 1)%Z with true in Fw. change (E.sid h) with (Z.of_nat i) in Fw. rewrite Nat2Z.id in Fw. apply top_flow; [lia|]. exact Fw.
  - exfalso. apply observed in O. destruct O as [_ (f' & c & item & os & B' & S' & _) _ _ _]. rewrite B in B'. injection B' as <-.
    assert (Pt : match d with Local => w_part_out w | Remote => w_part_in w end = None) by (now destruct d). rewrite Pt in S'. fold (ctx d w) in S'. cbn [HFH2Frames.step] in S'. destruct i as [|i]; [lia|].
    unfold HFH2Frames.block in S'. rewrite Dc in S'. discriminate S'.
Qed.
Lemma bulk_effect who app d i fin pl w w' : let x := Bulk i fin pl in fine x -> w_part_in w = None -> w_part_out w = None ->
  observe who app d (top_of (put who x)) pl w = Some w' -> effect who d x w w'.
Proof.
  intros x H Pi Po O. pose proof H as [[R0 R1] [L N]]. set (h := top_of (put who x)) in *.
  assert (B : E.to_block true h pl = inr (HFH2Frames.Data i fin false pl)).
  { unfold h, x, top_of, put, head_of, E.to_block. cbn [E.kind E.sid]. rewrite Nat2Z.id. destruct fin; reflexivity. }
  eapply (message_effect who app d x i (Payload fin pl (length pl)) (Data fin) h pl w w' _ (ctx d w)); try eassumption; try reflexivity; try discriminate.
  - cbn [HFH2Frames.step]. destruct i as [|i]; [lia|]. reflexivity.
  - unfold refills, h, x, top_of, put, head_of. cbn [E.kind E.size E.sid Z.eqb andb]. rewrite (proj2 (Z.ltb_lt _ _)) by (destruct pl; [now destruct N|cbn; lia]). rewrite flag_1, Nat2Z.id. reflexivity.
  - intros u Fw. rewrite opens_no in Fw by discriminate. apply bulk_flow; [split; assumption|exact Fw].
Qed.
(** A frame that belongs to no message. *)
Definition credit_fits d x w := match d,x with Remote, Give i n => i = 0 \/ In i (D.sending (w_flow w)) -> (win (w_flow w) i + n <= 2147483647)%Z | _,_ => True end.
Lemma control_effect who app d x w w' : let f := put (initiator who d) x in fine x -> credit_fits d x w -> (d = Local -> x <> Hello) ->
  (d = Remote -> x = Hello -> C.effective (w_ctl w) = HFH2ControlSettings.initial) ->
  match x with Top _ _ _ | Bulk _ _ _ => False | _ => True end -> w_part_in w = None -> w_part_out w = None ->
  Forall (fun v => HFH2Compression.limit v = 4096%N) (C.awaiting (w_ctl w)) -> (d = Local -> Forall (fun y => match y with AckSettings k => k = 4096%N | _ => True end) (w_due w)) ->
  observe who app d (top_of f) (load_of f) w = Some w' -> effect who d x w w'.
Proof.
  intros f H Cf NH Ei M Pi Po Aw Du O. apply observed in O. destruct O as [_ (f' & c & item & os & B & S & T & Se & Sn & G & _) Pp Fw _].
  assert (Pt : match d with Local => w_part_out w | Remote => w_part_in w end = None) by (now destruct d). rewrite Pt in S. fold (ctx d w) in S.
  assert (B' : f' = HFH2Frames.Other (match x with Give i _ => i | _ => 0 end)).
  { destruct x as [| |i n| | |l n]; try destruct M; unfold f in B; cbn [put top_of load_of snd] in B; [destruct (initiator who d)|..]; cbn [settings_frame] in B; unfold head_of, E.to_block in B; cbn [E.kind E.sid] in B; try rewrite Nat2Z.id in B; now injection B as <-. }
  subst f'. cbn [HFH2Frames.step] in S. injection S as <- Pn <-.
  assert (Pt' : w_part_in w' = None /\ w_part_out w' = None) by (destruct d; split; congruence).
  assert (Rp : forall c', (c' = match x with Got => HFHpack.acknowledge (ctx d w) 4096 | _ => ctx d w end) -> replay (ctx d w) [x] = Some (c',[])) by (intros c' ->; destruct x; try destruct M; reflexivity).
  (* what is observed is no message *)
  assert (Hs : (forall d', half d' (w_seen w') = half d' (w_seen w)) /\ ((forall l n, x <> Bye l n) -> received (w_snap w') = received (w_snap w)) /\
     (forall j, view (streams_of w') j = view (streams_of w) j) /\ seen (streams_of w') = seen (streams_of w)).
  { assert (Q : os = [] \/ (exists i, os = [Control d i Update]) \/ exists g, os = [Drain g] /\ exists l n, x = Bye l n).
    { revert Se. unfold f. destruct x as [| |i n| | |l n]; try destruct M; cbn [put top_of load_of snd]; [destruct (initiator who d)|..]; unfold seen_as, head_of; cbn [settings_frame E.kind E.sid Z.eqb Pos.eqb].
      - intros [= <-]. now left.
      - intros [= <-]. now left.
      - intros [= <-]. now left.
      - destruct (_ || _); intros [= <-]; [now left|right; left; eauto].
      - destruct (remote d); [|destruct (candid _ _ _); [intros [= <-]; now left|discriminate]]. destruct (parse_notice _) as [g|]; [|discriminate]. intros [= <-]. right. right. eauto 6. }
    rewrite Sn. destruct Q as [->|[(i & ->)|(g & -> & l & n & Xb)]].
    - cbn [goes] in G. injection G as G. unfold streams_of. rewrite <- G. repeat split; auto. intros d'. now rewrite app_nil_r.
    - split; [intros d'; apply half_quiet; discriminate|]. cbn [goes go] in G. destruct (book_move _ _ _ _ _) as [n|] eqn:Bm; [|discriminate]. cbn [option_map] in G. injection G as G.
      destruct (book_range _ _ _ _ _ _ Bm) as (_ & _ & t & A & ->). apply quiet_move in A as ->; [|now right]. unfold streams_of. rewrite <- G. cbn [advance_book streams received]. split; [auto|].
      split; [|rewrite write_seen; now destruct (view (streams (w_snap w)) i)]. intros j. destruct (Nat.eq_dec j i) as [->|N]; [apply write_here|].
      destruct (write_view (streams (w_snap w)) i (view (streams (w_snap w)) i) j N) as [X|(_ & _ & X & _)]; [exact X|]. now destruct (view (streams (w_snap w)) i).
    - split; [intros d'; apply half_quiet; discriminate|]. split; [intros N; now destruct (N l n)|]. cbn [goes go] in G. destruct (_ && _); [|discriminate]. injection G as G. unfold streams_of. rewrite <- G. auto. }
  destruct Hs as (H1 & H2 & H3 & H4).
  assert (Fl : flowed d x false (w_flow w) (w_flow w')).
  { rewrite opens_no in Fw by (unfold f; destruct x; try destruct M; cbn [put top_of head_of E.kind]; [destruct (initiator who d)|..]; discriminate). cbn [Datatypes.app] in Fw. destruct d; cbn [way] in Fw.
    - rewrite still_flow in Fw by (unfold f; destruct x; try destruct M; cbn [put top_of head_of E.kind]; try reflexivity; destruct (initiator who Local); reflexivity). injection Fw as <-. apply same_flow. destruct x; try destruct M; auto.
    - destruct x as [| |i n| | |l n]; try destruct M.
      + unfold f in Fw. rewrite quiet_in in Fw by auto. injection Fw as <-. now apply same_flow.
      + unfold f in Fw. rewrite quiet_in in Fw by auto. injection Fw as <-. now apply same_flow.
      + destruct (give_flow _ _ _ H Cf) as (u & Q & _ & Fu). unfold f in Fw. cbn [put top_of load_of snd] in Fw. rewrite Q in Fw. injection Fw as <-. exact Fu.
      + unfold f in Fw. rewrite quiet_in in Fw by eauto. injection Fw as <-. now apply same_flow. }
  assert (St : match x with
    | Hello => w_ctl w' = C.adopt (w_ctl w) (terms (other who)) /\ w_in w' = w_in w /\ w_out w' = w_out w /\ w_due w' = w_due w ++ [AckSettings 4096] /\ d = Remote
    | Got => ctx d w' = HFHpack.acknowledge (ctx d w) 4096 /\ ctx (flip d) w' = ctx (flip d) w /\
        match d with Local => w_ctl w' = w_ctl w /\ exists k, w_due w = AckSettings k :: w_due w' | Remote => w_due w' = w_due w /\ exists v vs, C.awaiting (w_ctl w) = v :: vs /\ w_ctl w' = C.confirm (w_ctl w) v vs end
    | Give i n => w_ctl w' = w_ctl w /\ w_in w' = w_in w /\ w_out w' = w_out w /\ match d with Local => w_due w = Refill i n :: w_due w' | Remote => w_due w' = w_due w end
    | _ => w_ctl w' = w_ctl w /\ w_in w' = w_in w /\ w_out w' = w_out w /\ w_due w' = w_due w end).
  { revert T. unfold f, settle. destruct x as [| |i n| | |l n]; try destruct M; cbn [put top_of load_of snd].
    - destruct d; [now destruct NH|]. specialize (Ei eq_refl eq_refl). rewrite Ei. cbn [initiator]. destruct (terms_ok (other who)) as (A1 & A2 & _ & A4). cbn [put] in A4.
      replace (E.kind _ =? 4)%Z with true by (now destruct who). replace (E.ack _) with false by (now destruct who).
      replace (parameters _) with (Some (params (other who))) by (now rewrite <- A4; destruct who). rewrite A1. destruct (C.started _); [|discriminate]. rewrite A2. cbn [ctx]. intros [= <- <- <- <-]. auto.
    - change (E.kind _ =? 4)%Z with true. change (E.ack _) with true. cbv iota. destruct d; cbn [ctx flip].
      + specialize (Du eq_refl). destruct (w_due w) as [|[k|p|j m] rest]; try discriminate. inversion Du as [|? ? K0 _]; subst. destruct (_ && _); [|discriminate]. intros [= <- <- <- <-]. eauto 6.
      + destruct (C.awaiting (w_ctl w)) as [|v vs] eqn:Av; [discriminate|]. inversion Aw as [|? ? V0 _]; subst. rewrite V0. destruct (_ && _); [|discriminate]. intros [= <- <- <- <-]. eauto 8.
    - change (E.kind _ =? 4)%Z with false. change (E.kind _ =? 6)%Z with false. change (E.kind _ =? 8)%Z with true. cbv iota. destruct (match d with Local => C.started _ | Remote => C.received _ end); [|discriminate].
      destruct d; cbn [remote negb andb ctx].
      + destruct (w_due w) as [|[k|p|j m] rest]; try discriminate. destruct (_ && _) eqn:X; [|discriminate]. apply andb_true_iff in X as [X1 X2]. apply Z.eqb_eq in X1, X2. cbn [head_of E.sid] in X1. destruct H as [N I]. rewrite put32_read in X2 by lia. apply Nat2Z.inj in X1. subst.
        intros [= <- <- <- <-]. auto.
      + change (refills _) with (@nil debt). rewrite app_nil_r. intros [= <- <- <- <-]. auto.
    - change (E.kind _ =? 4)%Z with false. change (E.kind _ =? 6)%Z with false. change (E.kind _ =? 8)%Z with false. cbv iota. destruct (match d with Local => C.started _ | Remote => C.received _ end); [|discriminate].
      cbn [andb]. change (refills _) with (@nil debt). rewrite app_nil_r. destruct d; cbn [ctx remote]; intros [= <- <- <- <-]; auto. }
  assert (Sf : match x with Got => True | _ => forall d', ctx d' w' = ctx d' w end) by (destruct x; try destruct M; try exact I; destruct St as (_ & A1 & A2 & _); intros []; cbn [ctx]; assumption).
  constructor.
  - exists []. split; [|rewrite H1; now rewrite app_nil_r]. apply Rp. destruct x; try destruct M; try (apply Sf). tauto.
  - split; [|apply H1]. destruct x; try destruct M; try (apply Sf). tauto.
  - exact Pt'.
  - destruct d, x; try destruct M; try tauto; now destruct NH.
  - destruct d, x; try destruct M; try tauto; now destruct NH.
  - destruct x; try destruct M; exact Fl.
  - destruct x; try destruct M; auto.
  - exact H2.
Qed.

(** ** What an end lets pass *)
Lemma observe_takes who app h pl w f c' item c ci co due os u s : E.check 16384 h = None -> E.size h = Z.of_nat (length pl) -> E.to_block true h pl = inr f ->
  w_part_in w = None -> HFH2Frames.step (HFHpack.decode lim) true (w_in w) None f = Advanced c' None item ->
  settle who Remote h pl (w_ctl w) c' (w_out w) (w_due w) = Some (c,ci,co,due) -> seen_as who Remote h pl item (streams_of w) = Some os ->
  D.run (w_flow w) (opens h (streams_of w) ++ [D.Frame D.In_ h pl]) = D.Fine u -> goes who (w_snap w) os = Some s ->
  judges who app s (w_seen w ++ os) os = true -> forallb (speaks who) os = true -> keeps Remote h (w_flow w) u = true -> exists w', observe who app Remote h pl w = Some w'.
Proof. intros A B Bl P S T O F G J K L. unfold observe. rewrite A, B, Z.eqb_refl, Bl, P, S, T, O. cbn [way andb]. rewrite F, G. cbv zeta. rewrite J, K, L. eexists. reflexivity. Qed.
(** The peer's side of a message frame is in order. *)
Record in_place who app w i e op t : Prop := {
  ip_op : message_op e = Some op;
  ip_goes : advance who (view (streams_of w) i) Remote op = Some t;
  ip_next : view (streams_of w) i = Idle -> owner i = initiator who Remote /\ forall j, In j (seen (streams_of w)) -> owner j = initiator who Remote -> j < i;
  ip_sound : t = HalfRemote \/ t = HFH2Push.Closed -> RefH2Watch.sound who i (w_seen w ++ [Frame Remote i e]) = true /\ owned who (w_snap w) i = true;
  ip_judged : t = HFH2Push.Closed -> judged who app i (w_seen w ++ [Frame Remote i e]) = true;
  ip_speaks : speaks who (Frame Remote i e) = true }.
Lemma placed who app w i e op t : stream i -> in_place who app w i e op t ->
  exists s, goes who (w_snap w) [Frame Remote i e] = Some s /\ judges who app s (w_seen w ++ [Frame Remote i e]) [Frame Remote i e] = true /\ forallb (speaks who) [Frame Remote i e] = true.
Proof.
  intros [R0 R1] [O A N Sd Jd Sp].
  assert (Bm : book_move who Remote i op (streams_of w) = Some (write (streams_of w) i t)).
  { unfold book_move. rewrite A. rewrite (proj2 (Z.ltb_lt _ _)), (proj2 (Z.leb_le _ _)) by lia. cbn [andb].
    destruct (allocate (view (streams_of w) i) t) eqn:K; [|reflexivity]. assert (I : view (streams_of w) i = Idle) by (destruct (view (streams_of w) i); (reflexivity || discriminate)).
    destruct (N I) as [O1 O2]. rewrite (proj2 (same_end_eq _ _) O1). cbn [negb orb andb].
    replace (forallb _ _) with true; [reflexivity|]. symmetry. apply forallb_forall. intros j J. destruct (same_end _ _) eqn:S; [|reflexivity]. apply same_end_eq in S. cbn. apply Nat.ltb_lt. auto. }
  exists (advance_book (w_snap w) (write (streams_of w) i t)). split; [|split].
  - cbn [goes go remote negb andb]. rewrite O. fold (streams_of w). now rewrite Bm.
  - cbn [judges forallb]. rewrite andb_true_r. unfold half_heard, shut. cbn [advance_book streams]. rewrite write_here. unfold owned in *. cbn [advance_book received] in *.
    destruct t; cbn [orb negb andb]; try reflexivity; (destruct Sd as [-> Ow]; [auto|]); try (rewrite Ow; reflexivity). rewrite Ow. cbn [andb]. now apply Jd.
  - cbn [forallb]. now rewrite Sp.
Qed.
Lemma opens_flow s i h pl : D.closes D.In_ h = false -> D.observed D.In_ h pl = [] -> i <> 0 -> ~ In i (D.used s) -> exists u, D.run s [D.Opens i; D.Frame D.In_ h pl] = D.Fine u.
Proof.
  intros A B N U. cbn [D.run D.one_item]. rewrite (proj2 (Nat.eqb_neq _ _) N). destruct (existsb _ _) eqn:Q; [now apply live_true in Q|]. cbn [orb]. rewrite A, B. cbn [D.audit]. eauto.
Qed.
Theorem top_taken who app w i fin pl c fs op t : let x := Top i fin pl in fine x -> w_part_in w = None -> C.received (w_ctl w) = true ->
  (view (streams_of w) i = Idle -> ~ In i (D.used (w_flow w))) -> HFHpack.decode lim (w_in w) pl = Some (c,fs) ->
  in_place who app w i (Fields (HFH2Frames.Headers fin) fs) op t -> exists w', observe who app Remote (top_of (put (other who) x)) (load_of (put (other who) x)) w = Some w'.
Proof.
  intros x H P Rc Us Dc IP. pose proof H as [R L]. destruct (put_reads (other who) x [] H) as (_ & Ck & Sz & _). cbn [x put top_of load_of snd] in *.
  destruct (placed _ _ _ _ _ _ _ R IP) as (s & G & J & K).
  assert (Fl : exists u, D.run (w_flow w) (opens (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) (streams_of w) ++ [D.Frame D.In_ (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) pl]) = D.Fine u).
  { unfold opens. cbn [head_of E.kind E.sid Z.eqb Pos.eqb andb]. rewrite Nat2Z.id. destruct (idle _ _) eqn:V.
    - apply opens_flow; [reflexivity|reflexivity|destruct R; lia|]. apply Us. unfold idle in V. now destruct (view _ _).
    - cbn [Datatypes.app D.run D.one_item]. change (D.closes D.In_ _) with false. change (D.observed D.In_ _ _) with (@nil HFH2FlowHistory.event). cbn [D.audit]. eauto. }
  destruct Fl as [u Fl]. eapply observe_takes with (f := HFH2Frames.First i (HFH2Frames.Headers fin) true pl) (item := Some (i,Fields (HFH2Frames.Headers fin) fs)); try eassumption; try reflexivity.
  - unfold head_of, E.to_block. cbn [E.kind E.sid]. rewrite Nat2Z.id. destruct fin; reflexivity.
  - destruct R as [R _]. cbn [HFH2Frames.step]. destruct i as [|i]; [lia|]. unfold HFH2Frames.block. now rewrite Dc.
  - unfold settle. cbn [head_of E.kind Z.eqb Pos.eqb]. rewrite Rc. reflexivity.
Qed.
Theorem bulk_taken who app w i fin d op t : let x := Bulk i fin d in fine x -> w_part_in w = None -> C.received (w_ctl w) = true ->
  in_place who app w i (Payload fin d (length d)) op t -> exists w', observe who app Remote (top_of (put (other who) x)) (load_of (put (other who) x)) w = Some w'.
Proof.
  intros x H P Rc IP. pose proof H as [R [L N]]. destruct (put_reads (other who) x [] H) as (_ & Ck & Sz & _). cbn [x put top_of load_of snd] in *.
  destruct (placed _ _ _ _ _ _ _ R IP) as (s & G & J & K).
  eapply observe_takes with (f := HFH2Frames.Data i fin false d) (item := Some (i,Payload fin d (length d))) (u := w_flow w); try eassumption; try reflexivity.
  - unfold head_of, E.to_block. cbn [E.kind E.sid]. rewrite Nat2Z.id. destruct fin; reflexivity.
  - destruct R as [R _]. cbn [HFH2Frames.step]. destruct i as [|i]; [lia|]. reflexivity.
  - unfold settle. cbn [head_of E.kind Z.eqb Pos.eqb]. rewrite Rc. reflexivity.
  - rewrite opens_no by discriminate. cbn [Datatypes.app D.run D.one_item]. change (D.closes D.In_ _) with false. change (D.observed D.In_ _ _) with (@nil HFH2FlowHistory.event). cbn [D.audit]. now rewrite eta_flow.
Qed.
Lemma u32_put n : (0 <= n < 2147483648)%Z -> u32 (oct (n / 16777216)) (oct (n / 65536)) (oct (n / 256)) (oct n) = n.
Proof. intros H. unfold u32, u24, u16. rewrite !oct_u8. Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations. lia. Qed.
Definition plain_state s := s = Open \/ s = HalfLocal \/ s = HalfRemote \/ s = HFH2Push.Closed.
Theorem control_taken who app w x : fine x -> credit_fits Remote x w -> w_part_in w = None -> C.started (w_ctl w) = true ->
  match x with
  | Hello => C.effective (w_ctl w) = HFH2ControlSettings.initial
  | Got => C.received (w_ctl w) = true /\ C.awaiting (w_ctl w) <> []
  | Give i n => C.received (w_ctl w) = true /\ (i <> 0 -> plain_state (view (streams_of w) i))
  | Bye l n => C.received (w_ctl w) = true /\ (l <= limit_of (received (w_snap w)))%Z /\ spared who (streams_of w) (Notice l n []) = true
  | _ => False end -> exists w', observe who app Remote (top_of (put (other who) x)) (load_of (put (other who) x)) w = Some w'.
Proof.
  intros H Cf P St M. destruct (put_reads (other who) x [] H) as (_ & Ck & Sz & _).
  assert (B : E.to_block true (top_of (put (other who) x)) (load_of (put (other who) x)) = inr (HFH2Frames.Other (match x with Give i _ => i | _ => 0 end))).
  { destruct x as [| |i n| | |l n]; try contradiction; cbn [put top_of load_of snd]; [destruct who; reflexivity|reflexivity| |reflexivity]. unfold head_of, E.to_block. cbn [E.kind E.sid]. now rewrite Nat2Z.id. }
  assert (S : HFH2Frames.step (HFHpack.decode lim) true (w_in w) None (HFH2Frames.Other (match x with Give i _ => i | _ => 0 end)) = Advanced (w_in w) None (Some (match x with Give i _ => i | _ => 0 end,Management))) by reflexivity.
  destruct x as [| |i n| | |l n]; try contradiction.
  - destruct (terms_ok (other who)) as (A1 & A2 & _ & A4).
    eapply observe_takes with (os := []) (u := w_flow w) (s := w_snap w); try eassumption; try reflexivity.
    + unfold settle. replace (E.kind _ =? 4)%Z with true by (now destruct who). replace (E.ack _) with false by (now destruct who). rewrite A4, M, A1, St. reflexivity.
    + now destruct who.
    + rewrite opens_no by (destruct who; discriminate). apply (quiet_in (w_flow w) (other who) Hello). auto.
    + now destruct who.
  - destruct M as [H0 H1]. destruct (C.awaiting (w_ctl w)) as [|v vs] eqn:Av; [now destruct H1|].
    eapply observe_takes with (os := []) (u := w_flow w) (s := w_snap w); try eassumption; try reflexivity.
    + unfold settle. cbn [put top_of head_of E.kind Z.eqb Pos.eqb load_of snd]. change (E.ack _) with true. cbv iota. rewrite Av, H0. reflexivity.
    + rewrite opens_no by discriminate. apply (quiet_in (w_flow w) (other who) Got). auto.
  - destruct M as [H0 H1]. destruct (give_flow _ _ _ H Cf) as (u & Fl & Ke & _).
    assert (Os : exists os s, seen_as who Remote (head_of 8 0 (Z.of_nat i) (put32 n)) (put32 n) (Some (i,Management)) (streams_of w) = Some os /\ goes who (w_snap w) os = Some s /\ (os = [] \/ os = [Control Remote i Update])).
    { unfold seen_as. cbn [head_of E.kind Z.eqb Pos.eqb remote andb]. destruct ((i =? 0) || shut (streams_of w) i) eqn:Q; [exists [], (w_snap w); auto|].
      apply orb_false_iff in Q as [Q1 Q2]. apply Nat.eqb_neq in Q1. exists [Control Remote i Update]. cbn [goes go]. fold (streams_of w).
      assert (A : advance who (view (streams_of w) i) Remote Update = Some (view (streams_of w) i)).
      { unfold shut in Q2. destruct (H1 Q1) as [X|[X|[X|X]]]; rewrite X in *; (reflexivity || discriminate). }
      unfold book_move. rewrite A. rewrite (proj2 (Z.ltb_lt _ _)), (proj2 (Z.leb_le _ _)) by (destruct H; lia). replace (allocate _ _) with false by (now destruct (view (streams_of w) i)). eexists. split; [reflexivity|]. split; [reflexivity|auto]. }
    destruct Os as (os & s & O & G & Sh).
    eapply observe_takes with (os := os) (u := u) (s := s); try eassumption; try reflexivity.
    + unfold settle. cbn [put top_of head_of E.kind Z.eqb Pos.eqb load_of snd remote negb andb]. rewrite H0. reflexivity.
    + destruct Sh as [->| ->]; reflexivity.
    + destruct Sh as [->| ->]; reflexivity.
  - destruct M as (M1 & M2 & M3).
    assert (Pn : parse_notice (put32 l ++ put32 n) = Some (Notice l n [])).
    { pose proof (put32_read l ltac:(destruct H; lia)) as A. pose proof (u32_put n ltac:(destruct H; lia)) as B0. unfold credit_of, put32 in A. unfold put32, parse_notice. cbn [Datatypes.app]. now rewrite A, B0. }
    eapply observe_takes with (os := [Drain (Notice l n [])]) (u := w_flow w); try eassumption; try reflexivity.
    + unfold settle. cbn [put top_of head_of E.kind Z.eqb Pos.eqb load_of snd remote negb andb]. rewrite M1. reflexivity.
    + unfold seen_as. cbn [put top_of head_of E.kind Z.eqb Pos.eqb load_of snd remote]. now rewrite Pn.
    + rewrite opens_no by discriminate. apply (quiet_in (w_flow w) (other who) (Bye l n)). eauto.
    + cbn [goes go last]. rewrite (proj2 (Z.leb_le 0 l)), (proj2 (Z.leb_le l _) M2) by (destruct H; lia). cbn [andb]. fold (streams_of w). rewrite M3. reflexivity.
Qed.
