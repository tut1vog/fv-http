(** Why an HTTP/3 connection is given up, and whose doing it is.

    [ground] says for every reason what has happened, in the terms of HF
    and on the octets that have come; [stops_grounded] shows that no
    connection is given up without it.  [blame3] sorts the reasons:

    - [Violation]: the peer broke a rule of HF.  For each of these
      reasons the ground names it.
    - [LocalLimit]: HF admits what came, and a bound of this program
      stands against it.
    - [OfTransport]: an event that QUIC excludes ([outside]).  It says
      nothing about the peer.
    - [OfThisSide]: a failure of this program.  It does not occur
      ([RefH3Safe.never_stuck]).

    [RefH2Fault] has a third class, refusals of the audit that show no
    fault of the peer.  There is none here ([no_audit_only]): a request
    stream is read by the functions of HF's audit themselves, and each
    refusal comes with what they refused. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec H3Stream2 HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe.
From FvHttp Require RefH2Fault HFQpackInput.
Import ListNotations.

(** ** Whose doing *)
Inductive cause3 := OfPeer (v : RefH2Fault.verdict) | OfTransport | OfThisSide.
Definition blame3 w :=
  match w with
  | LongInstruction | Flawed _ (Overlong _) => OfPeer RefH2Fault.LocalLimit
  | Breach _ _ | BadInstruction | BadFeedback | Flawed _ _ | Choked _ | Theirs _ => OfPeer RefH2Fault.Violation
  | Misused => OfTransport
  | Stuck => OfThisSide end.
Theorem no_audit_only w : blame3 w <> OfPeer RefH2Fault.AuditOnly.
Proof. destruct w as [| | | |? []| | | |]; discriminate. Qed.

(** ** The grounds *)
(** A flaw of a request stream: the stream has been read up to a point,
    [l] and [d], and this is what comes next. *)
Definition next_frame l f := exists z, read_one Open (l_rest l) = Next f z.
Definition event_of f := match f with FData b => Some (Data b) | FUnknown _ _ => Some Unknown | _ => None end.
Definition flaw_ground who d l f :=
  framed (l_seen l) (l_frames l) (l_rest l) /\ scan (l_dir l) (l_events l) = Some (l_phase l) /\
  match f with
  | Torn => read_one (if l_fin l then Fin else Open) (l_rest l) = FrameError
  | Misplaced => exists fr, next_frame l fr /\ placement who Requested fr = false
  | Promised => who = AtClient /\ exists p b, next_frame l (FPromise p b)
  | Unreadable b => next_frame l (FHeaders b) /\ parse_section lim (resident_table d) (l_id l) b = None /\ parse_section HFHpackWire.unlimited (resident_table d) (l_id l) b = None
  | Overlong b => next_frame l (FHeaders b) /\ parse_section lim (resident_table d) (l_id l) b = None /\ exists s, parse_section HFHpackWire.unlimited (resident_table d) (l_id l) b = Some s
  | Crowded => exists b s, next_frame l (FHeaders b) /\ parse_section lim (resident_table d) (l_id l) b = Some s /\ allowance d < blocked_count (actual d) (pending d ++ [s])
  | Undecodable => exists s, l_halt l = Some s /\ decode_section (resident_table d) false s = Failed
  | Disordered => exists e, scan (l_dir l) (l_events l ++ [e]) = None /\
      ((l_halt l = None /\ exists fr, next_frame l fr /\ event_of fr = Some e) \/ exists s fs, l_halt l = Some s /\ decode_section (resident_table d) false s = Decoded fs /\ e = Headers fs) end.
Lemma chew1_ground who d xs l f : lane_ok d xs l -> chew1 who d l = Foul f -> flaw_ground who d l f.
Proof.
  intros K. pose proof (lo_framed _ _ _ K) as F. pose proof (lo_scan _ _ _ K) as Sc. unfold chew1. destruct (l_quit l); [discriminate|]. intros H.
  assert (D : forall e, step (l_dir l) (l_phase l) e = None -> scan (l_dir l) (l_events l ++ [e]) = None).
  { intros e E. unfold scan in *. rewrite resume, Sc. cbn [consume]. now rewrite E. }
  unfold flaw_ground. split; [exact F|]. split; [exact Sc|].
  destruct (l_halt l) as [s|] eqn:Hl.
  - destruct (decode_section _ _ _) as [| |fs] eqn:De; try discriminate; [injection H as <-; eauto|]. destruct (step _ _ _) eqn:St; [discriminate|]. injection H as <-. exists (Headers fs). split; [now apply D|]. right. eauto.
  - destruct (read_one _ _) as [| | | |fr z] eqn:R; try discriminate; [injection H as <-; reflexivity|]. apply next_open in R. assert (Nx : next_frame l fr) by (now exists z).
    destruct (placement who Requested fr) eqn:Pl; [|injection H as <-; eauto].
    assert (T : forall e, event_of fr = Some e -> tell d l e z fr = Foul f -> f = Disordered /\ exists e, scan (l_dir l) (l_events l ++ [e]) = None /\ ((@None section = None /\ exists fr, next_frame l fr /\ event_of fr = Some e) \/ exists s fs, @None section = Some s /\ decode_section (resident_table d) false s = Decoded fs /\ e = Headers fs)).
    { intros e Ev. unfold tell. destruct (step _ _ _) eqn:St; [discriminate|]. intros [= <-]. split; [reflexivity|]. exists e. split; [now apply D|]. left. eauto. }
    destruct fr; try (destruct who; discriminate).
    + destruct (T _ eq_refl H) as [-> X]. exact X.
    + destruct (parse_section lim _ _ _) as [s|] eqn:P.
      * destruct (enqueue d s) eqn:En; [discriminate|]. injection H as <-. unfold enqueue in En. destruct (_ <=? _) eqn:Le in En; [discriminate|]. apply Nat.leb_gt in Le. eauto.
      * destruct (parse_section HFHpackWire.unlimited _ _ _) as [s|] eqn:U; injection H as <-; eauto.
    + injection H as <-. destruct who; [eauto|discriminate].
Qed.
Lemma step_allowance d op d' : decoder_step d op d' -> allowance d' = allowance d.
Proof. inversion 1 as [s d0 E| | | |]; subst; try reflexivity. unfold enqueue in E. destruct (_ <=? _); [now injection E as <-|discriminate]. Qed.
Lemma trace_allowance p who seen d xs d' : trace p who seen d xs d' -> allowance d' = allowance d.
Proof. induction 1 as [|d s o n tail final [H _] _ _ IH]; [reflexivity|]. rewrite IH. now apply step_allowance with o. Qed.
Lemma chew_foul who seen d0 a b : forall fuel d xs l f, held who seen d0 d xs (a ++ l :: b) -> chew fuel who d xs l = inr f ->
  exists d' xs' l', held who seen d0 d' xs' (a ++ l' :: b) /\ same_stream l l' /\ resident_table d' = resident_table d /\ chew1 who d' l' = Foul f.
Proof.
  induction fuel as [|n IH]; intros d xs l f H; cbn [chew]; [discriminate|]. destruct (chew1 who d l) as [|g|d1 ys l1] eqn:C; [discriminate| |].
  - intros [= <-]. exists d,xs,l. split; [exact H|]. split; [repeat split|]. auto.
  - destruct (chew1_held _ _ _ _ _ _ _ _ _ _ _ H C) as (H1 & A1 & A2 & A3 & A4 & A5 & _ & A7). intros E. destruct (IH _ _ _ _ H1 E) as (d' & xs' & l' & B1 & (C1 & C2 & C3 & C4 & C5) & B3 & B4).
    exists d',xs',l'. split; [exact B1|]. split; [repeat split; congruence|]. split; [congruence|exact B4].
Qed.
Lemma sweep_foul who seen d0 : forall todo d xs past id f, held who seen d0 d xs (past ++ todo) -> sweep who d xs past todo = inr (id,f) ->
  exists l d' xs' l' a b, In l todo /\ l_id l = id /\ same_stream l l' /\ held who seen d0 d' xs' (a ++ l' :: b) /\ resident_table d' = resident_table d /\ chew1 who d' l' = Foul f /\
    forall x, In x (a ++ l' :: b) -> exists y, In y (past ++ todo) /\ same_stream y x.
Proof.
  induction todo as [|l todo IH]; intros d xs past id f H; cbn [sweep]; [discriminate|]. destruct (chew _ _ _ _ _) as [[[d1 xs1] l1]|g] eqn:C.
  - destruct (chew_held _ _ _ _ _ _ _ _ _ _ _ _ H C) as (H1 & S1 & S2 & S3 & S4 & S5 & A6 & _). intros E. change (l1 :: todo) with ([l1] ++ todo) in H1. rewrite app_assoc in H1.
    destruct (IH _ _ _ _ _ H1 E) as (x & d' & xs' & l' & a & b & I & B1 & B2 & B3 & B4 & B5 & B6). exists x,d',xs',l',a,b. split; [now right|]. do 3 (split; [assumption|]). split; [congruence|]. split; [exact B5|].
    intros q Q. destruct (B6 _ Q) as (y & Y & (Z1 & Z2 & Z3 & Z4 & Z5)). rewrite !in_app_iff in Y. destruct Y as [[Y|[Y|[]]]|Y]; [exists y; split; [apply in_or_app; now left|repeat split; assumption]| |exists y; split; [apply in_or_app; right; now right|repeat split; assumption]].
    subst y. exists l. split; [apply in_or_app; right; now left|repeat split; congruence].
  - intros [= <- <-]. destruct (chew_foul _ _ _ _ _ _ _ _ _ _ H C) as (d' & xs' & l' & B1 & B2 & B3 & B4). exists l,d',xs',l',past,todo. split; [now left|]. do 5 (split; [first [assumption|reflexivity]|]).
    intros q Q. apply in_app_or in Q as [Q|[<-|Q]]; [exists q; split; [apply in_or_app; now left|repeat split]|exists l; split; [apply in_or_app; right; now left|exact B2]|exists q; split; [apply in_or_app; right; now right|repeat split]].
Qed.
(** The lane that is refused holds the octets of its stream so far; and
    the decoder is the one that has read everything before, on this stream
    and on the others. *)
Definition flawed_at (es : list event3) who (part : nat -> bytes -> bool -> HFH3Frames.direction -> Prop) id f := exists l d, l_id l = id /\ identifiers AtClient Bidi id /\ l_quit l = false /\ part id (l_seen l) (l_fin l) (l_dir l) /\ (exists z, heard es id = l_seen l ++ z /\ (l_fin l = false -> z = [])) /\
  allowance d = blocked_room /\ (exists xs seen a b, held who seen (m_dec fresh_in) d xs (a ++ l :: b) /\ forall x, In x (a ++ l :: b) -> exists z, heard es (l_id x) = l_seen x ++ z) /\ flaw_ground who d l f.
Lemma flawed_over es who (o o' : nat -> bytes -> bool -> HFH3Frames.direction -> Prop) id f : (forall x fin dir, o id x fin dir -> o' id x fin dir) -> flawed_at es who o id f -> flawed_at es who o' id f.
Proof. intros H (l & d & A & B & C & D & E). exists l,d. do 3 (split; [assumption|]). split; [auto|exact E]. Qed.
(** The peer's part of a stream that is read: ended or not, a request or a
    response. *)
Definition part_in c id x fin dir := exists l, lane_of (m_lanes (c_in c)) id = Some l /\ l_seen l = x /\ l_fin l = fin /\ l_dir l = dir /\ l_quit l = false.
(** The same with one event more. *)
Definition part_then es c e id x fin dir := (fin = true -> part_in c id x true dir \/ (heard es id = x /\ exists d, e = H3Came d /\ r3_sid d = id /\ r3_fin d = true)) /\
  ((exists x' fin', part_in c id x' fin' dir) \/ (c_server c = true /\ dir = Request)).
Lemma part_same es c e id x fin dir : part_in c id x fin dir -> part_then es c e id x fin dir.
Proof. intros H. split; [intros ->; now left|left; eauto]. Qed.
Lemma settle_grounded es acts n c w : core es acts n c -> c_life c = Running3 -> settle c = Stops w -> exists id f, w = Flawed id f /\ flawed_at es (me c) (part_in c) id f.
Proof.
  intros K R E. pose proof (settle_right _ _ _ _ K R) as S. rewrite E in S. destruct S as (id & f & -> & S). exists id,f. split; [reflexivity|]. destruct K as [K _].
  unfold swept in S. destruct (sweep _ _ _ _ _) as [[[? ?] ?]|[i g]] eqn:W; [discriminate|]. injection S as -> ->.
  destruct (sweep_foul _ _ _ _ _ _ [] _ _ (co_in _ _ _ K) W) as (l & d' & xs' & l' & a & b & I & Il & (Q1 & Q2 & Q3 & Q4 & Q5) & H & T & C & Fr). exists l',d'.
  assert (Lk : lane_of (m_lanes (c_in c)) id = Some l).
  { pose proof (he_apart _ _ _ _ _ _ (co_in _ _ _ K)) as Ap. clear -Ap I Il. induction (m_lanes (c_in c)) as [|x ls IH]; [destruct I|]. cbn [map] in Ap. inversion Ap as [|? ? N1 N2]; subst. unfold lane_of. cbn [find].
    destruct I as [->|I]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (l_id x) (l_id l)) as [E|]; [destruct N1; rewrite E; now apply in_map|now apply IH]. }
  pose proof (he_lanes _ _ _ _ _ _ H) as F. apply Forall_app in F as [_ F]. pose proof (Forall_inv F) as Ok. clear F.
  assert (Qu : l_quit l' = false) by (unfold chew1 in C; destruct (l_quit l'); [discriminate|reflexivity]).
  split; [congruence|]. split; [exact (proj1 (in_lane _ _ _ _ _ K Lk))|]. split; [exact Qu|]. split; [exists l; split; [exact Lk|repeat split; congruence]|]. split.
  - destruct (co_heard _ _ _ K _ _ Lk) as (z & Z & Z0). exists z. rewrite Q5, Q3. split; [exact Z|]. apply Z0. congruence.
  - pose proof (he_trace _ _ _ _ _ _ H) as Tr. split; [exact (trace_allowance _ _ _ _ _ _ Tr)|]. split; [|now apply chew1_ground with xs'].
    exists xs',(d_kinds (c_door c)),a,b. split; [exact H|]. intros x X. destruct (Fr _ X) as (y & Y & (Z1 & _ & _ & _ & Z5)). cbn [app] in Y. rewrite Z1, Z5.
    assert (Ly : lane_of (m_lanes (c_in c)) (l_id y) = Some y).
    { pose proof (he_apart _ _ _ _ _ _ (co_in _ _ _ K)) as Ap. clear -Ap Y. induction (m_lanes (c_in c)) as [|q ls IH]; [destruct Y|]. cbn [map] in Ap. inversion Ap as [|? ? N1 N2]; subst. unfold lane_of. cbn [find].
      destruct Y as [->|Y]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (l_id q) (l_id y)) as [E|]; [destruct N1; rewrite E; now apply in_map|now apply IH]. }
    destruct (co_heard _ _ _ K _ _ Ly) as (z & Z & _). eauto.
Qed.

(** ** Events that QUIC excludes *)
(** Before the handshake nothing comes; the handshake is over once, and
    with the protocol that was asked for; a stream has a number of QUIC
    (RFC 9000 §§2.1, 16), and only this side opens those of its own kind:
    the server has no bidirectional ones, and a client those of [c]. *)
Definition foreign c id := ~ identifiers (opposite (me c)) Uni id /\ (~ identifiers AtClient Bidi id \/ (c_server c = false /\ known c id = false)) /\ (c_server c = false -> id mod 4 <> 1).
Definition outside c e :=
  match c_life c with
  | Waiting3 => match e with H3Begin p => p <> alpn_h3 | H3Came _ | H3Reset _ _ | H3Stopped _ _ => True | _ => False end
  | _ => match e with H3Begin _ => True | H3Came d => foreign c (r3_sid d) | H3Reset id _ => foreign c id | _ => False end end.
(** ** The grounds of all reasons *)
(** What the peer's encoder stream says, up to the instruction at fault. *)
Definition instruction_at who es seen u y := exists id rest, identifiers (opposite who) Uni id /\ In (id,HFH3Control.Encoder) seen /\ RefH3Door.typed (heard es id) HFH3Control.Encoder rest /\ drained (resident_table (m_dec fresh_in)) rest u y.
Definition ground es c e w :=
  match w with
  | Breach id b => identifiers (opposite (me c)) Uni id /\ faulted (me c) (d_kinds (c_door c)) id (heard es id) ((exists d, e = H3Came d /\ r3_sid d = id /\ r3_fin d = true) \/ exists code, e = H3Reset id code) b
  | BadInstruction => exists seen u y, instruction_at (me c) es seen u y /\
      (HFQpackInput.inspect (read_instruction HFHpackWire.unlimited) y HFQpackInput.Invalid \/ exists cmd z, read_instruction lim y = Some (cmd,z) /\ apply_instruction u cmd = None)
  | LongInstruction => exists seen u y, instruction_at (me c) es seen u y /\ read_instruction lim y = None /\ exists cz, read_instruction HFHpackWire.unlimited y = Some cz
  | BadFeedback => exists id rest y f z, identifiers (opposite (me c)) Uni id /\ RefH3Door.typed (heard es id) HFH3Control.Decoder rest /\ heeded rest y /\ read_feedback HFHpackWire.unlimited y = Some (f,z) /\
      forall cap bound, feedback_error (fresh cap bound) f = Some DecoderStreamError
  | Flawed id f => flawed_at es (me c) (part_then es c e) id f
  | Choked id => (id = my_control (c_server c) \/ id = my_decoder (c_server c)) /\ exists code, e = H3Stopped id code
  | Theirs id => c_server c = false /\ id mod 4 = residue AtServer Bidi /\ ((exists d, e = H3Came d /\ r3_sid d = id) \/ exists code, e = H3Reset id code)
  | Misused => outside c e
  | Stuck => False end.
Lemma fresh_feedback f : (forall id, f <> Cancel id) -> forall cap bound, feedback_error (fresh cap bound) f = Some DecoderStreamError.
Proof.
  intros N cap bound. unfold feedback_error. destruct f as [id|id|n]; [reflexivity|destruct (N id eq_refl)|]. cbn [respond fresh dynamic outstanding budget]. change (HFQpackState.known (fresh cap bound)) with 0.
  destruct ((0 <? n) && (0 + n <=? inserted (start cap))) eqn:E; [|reflexivity]. apply andb_true_iff in E as [E1 E2]. apply Nat.ltb_lt in E1. apply Nat.leb_le in E2. cbn in E2. lia.
Qed.
Lemma uni_grounded es acts c d w : sound es acts c -> c_life c = Running3 -> identifiers (opposite (me c)) Uni (r3_sid d) -> uni_came c d = Stops w -> ground (es ++ [H3Came d]) c (H3Came d) w.
Proof.
  intros So R Nu. pose proof So as [K B C D E F]. unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr'|b] eqn:U.
  2: { intros [= <-]. cbn [ground]. split; [exact Nu|]. pose proof (uni_right _ _ _ _ (r3_data d) (r3_fin d) (co_door _ _ _ (proj1 K)) Nu) as X. rewrite U in X. rewrite heard_snoc, heard1_here.
       clear -X. destruct b as [r]. destruct r; cbn [faulted] in *; auto. destruct X as [X Y]. split; [left; eauto|exact Y]. }
  pose proof (uni_core _ _ _ _ _ _ K Nu U) as K1. set (c1 := with_door c dr') in *.
  assert (St : forall c2, core (es ++ [H3Came d]) acts (count c) c2 -> c_life c2 = Running3 -> c_server c2 = c_server c -> m_lanes (c_in c2) = m_lanes (c_in c) -> settle c2 = Stops w -> ground (es ++ [H3Came d]) c (H3Came d) w).
  { intros c2 K2 R2 S2 L2 W. destruct (settle_grounded _ _ _ _ _ K2 R2 W) as (id & f & -> & G). unfold me in G. rewrite S2 in G. eapply flawed_over; [|exact G]. intros x fin dir (l & L & Fi). apply part_same. exists l. now rewrite <- L2. }
  destruct (kind_of (d_kinds dr') (r3_sid d)) as [k|] eqn:Kd; [|now apply (St c1)].
  assert (Ty : HFH3Audit.typed (me c) (d_kinds dr') (r3_sid d) k) by (split; [exact Nu|now apply kind_in]).
  destruct k; try (now apply (St c1)).
  - destruct (encoder_reads _ _ _ _ _ _ K D Nu U Kd) as (rest & Tr & Dr). set (y := c_ins c ++ payload (c_door c) (r3_sid d) (r3_data d)) in *.
    change (c_ins c1) with (c_ins c). fold y. change (c_in c1) with (c_in c).
    pose proof (instruct_right (me c) (d_kinds dr') (m_dec fresh_in) (r3_sid d) Ty (S (length y)) (c_in c) y (co_in _ _ _ (proj1 K1))) as I.
    destruct (instruct _ _ _ _) as [[m z]|w'].
    + destruct I as (I1 & I2 & _). apply St; [|exact R|reflexivity|exact I2]. destruct K1 as [K1 S1]. split.
      * destruct K1 as [X1 X2 X3 X4 X5 X6 X7 X8 X9 X10]. constructor; auto; change (c_in (with_ins (with_in c1 m) z)) with m; rewrite I2; auto.
      * apply side_onward with c1; [exact S1|repeat split| |now apply cut_same]. intros j. change (c_in (with_ins (with_in c1 m) z)) with m. rewrite I2. change (c_in c1) with (c_in c). destruct (lane_of _ j) as [x|]; [|reflexivity]. exists x. split; [reflexivity|]. split; [apply evolves_refl|reflexivity].
    + intros [= <-]. destruct I as (u & v & I1 & I2). assert (At : instruction_at (me c) (es ++ [H3Came d]) (d_kinds dr') u v).
      { exists (r3_sid d),rest. split; [exact Nu|]. split; [exact (proj2 Ty)|]. split; [exact Tr|]. eapply drained_trans; [exact Dr|exact I1]. }
      destruct I2 as [(-> & I2)|[(-> & I2 & I3)|(-> & I2 & I3)]]; cbn [ground]; exists (d_kinds dr'),u,v; (split; [exact At|]); [now right|left; now apply hopeless|auto].
  - destruct (decoder_reads _ _ _ _ _ _ K D Nu U Kd) as (rest & Tr & Dr). change (c_ack c1) with (c_ack c). set (y := c_ack c ++ payload (c_door c) (r3_sid d) (r3_data d)) in *.
    pose proof (attend_right (S (length y)) y) as I. destruct (attend _ _) as [z|]; [discriminate|]. intros [= <-]. destruct I as (v & f & z & I1 & I2 & I3).
    cbn [ground]. exists (r3_sid d),rest,v,f,z. split; [exact Nu|]. split; [exact Tr|]. split; [eapply heeded_trans; [exact Dr|exact I1]|]. split; [exact I2|now apply fresh_feedback].
Qed.

Theorem stops_grounded c0 t c e w : opened3 c0 -> alive c0 t c -> stopped c e w -> ground (events3 t ++ [e]) c e w.
Proof.
  intros Op [[Wt ->]|(So & R & _)] S.
  { assert (W0 : c_life c0 = Waiting3).
    { destruct Op as [(name & ->)|(name & jobs & E)]; [reflexivity|]. unfold conn3_client in E. destruct (_ && _); [|discriminate]. now injection E as <-. }
    unfold stopped in S. rewrite W0 in S. destruct S as (-> & P & L & N). cbn [ground]. unfold outside. rewrite W0. destruct e as [p| | | | | |j]; auto; [|destruct L; now left|destruct L; right; eauto].
    intros ->. specialize (P _ eq_refl). rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in P. discriminate. }
  unfold stopped in S. rewrite R in S. destruct S as [S N]. unfold live_step in S. destruct (running_step c e) as [|w'] eqn:X; [discriminate|]. injection S as ->.
  assert (Out : forall id, peer_uni (c_server c) id = false -> request_id id = false \/ (c_server c = false /\ known c id = false) -> (negb (c_server c) && (id mod 4 =? 1)) = false -> foreign c id).
  { intros id A B D. split; [intros U; apply peer_uni_right in U; congruence|]. split.
    - destruct B as [B|B]; [left; intros U; apply request_right in U; congruence|now right].
    - intros V. rewrite V in D. now apply Nat.eqb_neq in D. }
  pose proof So as [[K Sd] B C D E F]. destruct e as [p|d|id code|id code| | |id]; cbn [running_step] in X.
  - injection X as <-. cbn [ground]. unfold outside. now rewrite R.
  - cbv zeta in X. destruct (peer_uni _ _) eqn:U; [apply uni_grounded with (acts := acts3 t); auto; now apply peer_uni_right|].
    destruct (request_id _) eqn:Q.
    + assert (Nu := proj1 (request_right _) Q). unfold request_step in X. cbv zeta in X. destruct (known c (r3_sid d)) eqn:Kn.
      * pose proof (request_fair _ _ _ _ So R Nu) as Fr. unfold request_step in Fr. cbv zeta in Fr. rewrite Kn in Fr.
        unfold known in Kn. destruct (lane_of (m_lanes (c_in c)) (r3_sid d)) as [l|] eqn:L; [|discriminate].
        set (c1 := with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))) in *.
        assert (K1 : core (events3 t ++ [H3Came d]) (acts3 t) (count c) c1).
        { split; [now apply base_pour with l|]. apply side_more. apply side_onward with c; [exact Sd|repeat split| |now apply cut_same]. now apply poured_onward. }
        destruct (settle_grounded _ _ _ _ _ K1 R X) as (id & f & -> & G). eapply flawed_over; [|exact G]. intros x fin dir (y & Y & Sn & Fi & Di). unfold c1 in Y.
        change (m_lanes (c_in (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))))) with (change (m_lanes (c_in c)) (r3_sid d) (poured (r3_data d) (r3_fin d))) in Y.
        rewrite change_lookup in Y by (intros q; unfold poured; now destruct (_ || _)). destruct (Nat.eqb_spec id (r3_sid d)) as [->|Nq]; [|apply part_same; exists y; auto].
        rewrite L in Y. cbn [option_map] in Y. injection Y as <-. unfold poured in Sn, Fi, Di. destruct (l_fin l || l_quit l) eqn:Fq; [apply part_same; exists l; auto|]. cbn [l_fin l_dir l_seen] in Sn, Fi, Di. split; [intros ->; right|left; exists (l_seen l),(l_fin l),l; auto].
        split; [|exists d; auto]. apply orb_false_iff in Fq as [Q1 Q2]. destruct (co_heard _ _ _ K _ _ L) as (z & Z & Z0). rewrite heard_snoc, heard1_here, Z, (Z0 Q2 Q1), app_nil_r. exact Sn.
      * destruct (c_server c) eqn:Sv; cbn [negb] in X.
        -- destruct (late c (r3_sid d)) eqn:La; [unfold refuse3 in X; destruct (lane_of _ _); discriminate|]. unfold known in Kn. destruct (lane_of (m_lanes (c_in c)) (r3_sid d)) as [l|] eqn:L; [discriminate|].
           pose proof (enrolled_core _ _ _ _ _ (conj K Sd) Sv Nu L La) as K1.
           destruct (settle_grounded _ _ _ _ _ K1 R X) as (id & f & -> & G). eapply flawed_over; [|exact G]. intros x fin dir (y & Y & Sn & Fi & Di).
           change (m_lanes (c_in (with_in c (pour (enroll (c_in c) (r3_sid d) Request) (r3_sid d) (r3_data d) (r3_fin d))))) with (change (m_lanes (c_in c) ++ [new_lane (r3_sid d) Request]) (r3_sid d) (poured (r3_data d) (r3_fin d))) in Y.
           rewrite change_lookup, lane_app in Y by (intros q; unfold poured; now destruct (_ || _)). destruct (Nat.eqb_spec id (r3_sid d)) as [->|Nq].
           ++ rewrite L in Y. unfold lane_of in Y. cbn [find new_lane l_id] in Y. rewrite Nat.eqb_refl in Y. cbn [option_map] in Y. injection Y as <-. cbn in Sn, Fi, Di. destruct Di as [Di _]. split; [intros ->; right; split; [|exists d; auto]|right; auto]. now rewrite heard_snoc, heard1_here, (co_new _ _ _ K _ Nu L).
           ++ apply part_same. exists y. split; [|auto]. destruct (lane_of (m_lanes (c_in c)) id); [exact Y|]. unfold lane_of in Y. cbn [find new_lane l_id] in Y. rewrite (proj2 (Nat.eqb_neq _ _)) in Y by congruence. discriminate.
        -- injection X as <-. cbn [ground]. unfold outside. rewrite R. apply Out; [exact U|right; auto|]. destruct (_ && _) eqn:Z; [|reflexivity]. apply andb_true_iff in Z as [_ Z]. apply Nat.eqb_eq in Z. destruct Nu as [_ Nu]. rewrite Nu in Z. discriminate.
    + destruct (negb _ && _) eqn:Z; injection X as <-.
      * apply andb_true_iff in Z as [Z1 Z2]. apply negb_true_iff in Z1. apply Nat.eqb_eq in Z2. cbn [ground]. repeat (split; [assumption|]). left. eauto.
      * cbn [ground]. unfold outside. rewrite R. apply Out; auto.
  - destruct (peer_uni _ _) eqn:U.
    + destruct (uni_reset _ _) as [b|] eqn:Ur; [|discriminate]. injection X as <-. cbn [ground]. split; [now apply peer_uni_right|]. rewrite heard_snoc, app_nil_r.
      unfold uni_reset, ended_stream in Ur. destruct (kind_of (d_kinds (c_door c)) id) as [k|] eqn:Kd; [|discriminate]. destruct (critical k) eqn:Cr; [|discriminate]. injection Ur as <-.
      cbn [faulted]. split; [right; eauto|]. exists k. split; [exact Cr|]. left. now apply kind_in.
    + destruct (request_id _) eqn:Q.
      * destruct (c_server c) eqn:Sv; [destruct (over3 c id); [discriminate|]; unfold refuse3 in X; destruct (lane_of (m_lanes (c_in c)) id); discriminate|].
        destruct (known c id) eqn:Kn; [destruct (got c id); [discriminate|]; unfold finish in X; destruct (forallb _ _); discriminate|]. injection X as <-. cbn [ground]. unfold outside. rewrite R. apply Out; [exact U|right; auto|].
        destruct (_ && _) eqn:Z; [|reflexivity]. apply andb_true_iff in Z as [_ Z]. apply Nat.eqb_eq in Z. apply request_right in Q. destruct Q as [_ Nu]. rewrite Nu in Z. discriminate.
      * destruct (negb _ && _) eqn:Z; injection X as <-.
        -- apply andb_true_iff in Z as [Z1 Z2]. apply negb_true_iff in Z1. apply Nat.eqb_eq in Z2. cbn [ground]. repeat (split; [assumption|]). right. eauto.
        -- cbn [ground]. unfold outside. rewrite R. apply Out; auto.
  - destruct (my_critical c id) eqn:M; [injection X as <-|].
    + cbn [ground]. split; [|eauto]. unfold my_critical in M. apply orb_true_iff in M as [M|M]; apply Nat.eqb_eq in M; auto.
    + destruct (_ && _); [|discriminate]. unfold refuse3 in X. destruct (lane_of _ _); discriminate.
  - unfold leave3 in X. destruct (c_server c), (c_cut c); try discriminate. destruct (_ <? _)%Z; discriminate.
  - contradiction.
  - unfold cancel3 in X. destruct (negb _); [discriminate|]. destruct (c_server c); [destruct (over3 c id); [discriminate|]; unfold refuse3 in X; destruct (lane_of _ _); discriminate|].
    destruct (got c id); [discriminate|]. cbn [leave and_then] in X. unfold finish in X. destruct (forallb _ _); discriminate.
Qed.
