(** RFC 9113 §§5.2, 6.9: every DATA frame that REF sends is allowed by
    [HFH2DebtHistory.sender_complies], the judgement that the role list
    requires of an HTTP/2 sender. The log starts at [fresh] and records
    frames in the order in which the endpoint processed them. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes H2Wire H2Frame H2State H2Flow H2Settings H2Resp H2Enc
  RefH2 RefH2Proof.
From FvHttp Require H2Send HFH2Control HFH2StateFlow HFH2Envelope HFH2Credit HFH2FlowHistory HFH2DebtHistory.
Import ListNotations.
Module D := HFH2DebtHistory.
Module E := HFH2Envelope.
Module W := HFH2StateFlow.
Local Abbreviation length := List.length.
Local Open Scope Z_scope.

(** ** A decoded frame in the vocabulary of the log *)

Definition head f :=
  E.Header (Z.of_nat (length (f_payload f))) (Z.of_nat (f_type f))
    (Z.land (Z.of_nat (f_flags f)) (E.mask (Z.of_nat (f_type f)))) (Z.of_nat (f_sid f)).
Definition out f := D.Frame D.Out (head f) (f_payload f).
Definition got f := D.Frame D.In_ (head f) (f_payload f).
Definition arrived x := exists h pl, x = D.Frame D.In_ h pl.

Lemma received_calm s h pl : (exists u, D.one_item s (D.Frame D.In_ h pl) = D.Fine u) \/
  D.one_item s (D.Frame D.In_ h pl) = D.PeerFault.
Proof.
  cbn [D.one_item]. destruct (D.closes _ _); [eauto|].
  destruct (D.observed _ _ _) as [|[] [|]]; try destruct (D.spoils _ _ _); eauto;
    destruct (D.audit _ _ _ _ _) as [[[? ?] ?]|]; eauto.
Qed.
Definition control f := f_type f = FT_SETTINGS \/ f_type f = FT_PING.
Definition calm x := arrived x \/ exists f, control f /\ x = out f.
Lemma control_out s f : control f -> D.one_item s (out f) = D.Fine s.
Proof. destruct f as [t g i pl], s. unfold control,out,head. cbn [f_type f_flags f_payload f_sid]. intros [-> | ->]; reflexivity. Qed.
Lemma blameless l : Forall calm l -> forall s, D.run s l <> D.Breach /\ D.run s l <> D.BadLog.
Proof.
  induction 1 as [|x l A _ IH]; intros s; [split; discriminate|].
  destruct A as [(h & pl & ->)|(f & C & ->)].
  - destruct (received_calm s h pl) as [(u & R)|R]; cbn [D.run]; rewrite R; [apply IH|split; discriminate].
  - cbn [D.run]. rewrite control_out by exact C. apply IH.
Qed.

Lemma number_31 a b c d : HFH2Control.stream_id a b c d = Z.of_nat (be31 a b c d).
Proof.
  unfold HFH2Control.stream_id,HFH2Control.u32,HFH2Control.u24,HFH2Control.u16,HFH2Control.u8,be31.
  pose proof (Byte.to_nat_bounded a). pose proof (Byte.to_nat_bounded b).
  pose proof (Byte.to_nat_bounded c). pose proof (Byte.to_nat_bounded d).
  unfold bnat. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_mod.
  change (Z.of_nat 128) with 128. change (Z.of_nat 256) with 256.
  replace (Z.of_nat 65536) with 65536 by reflexivity.
  replace (Z.of_nat 16777216) with 16777216 by (vm_compute; reflexivity).
  set (p := Z.of_nat (Byte.to_nat a)). set (q := Z.of_nat (Byte.to_nat b)).
  set (r := Z.of_nat (Byte.to_nat c)). set (t := Z.of_nat (Byte.to_nat d)).
  assert (0 <= p <= 255) by (unfold p; lia). assert (0 <= q <= 255) by (unfold q; lia).
  assert (0 <= r <= 255) by (unfold r; lia). assert (0 <= t <= 255) by (unfold t; lia).
  clearbody p q r t. clear - H3 H4 H5 H6.
  symmetry. apply (Z.mod_unique _ _ (p / 128)); [left|];
    pose proof (Z.mod_pos_bound p 128 ltac:(lia)); pose proof (Z.div_mod p 128 ltac:(lia)); lia.
Qed.

(** ** What REF keeps true of its windows

    [due] is what is still to be sent. The windows of [wins] are those
    of the receiving pass, which does not see DATA leaving. *)
Definition weight (due : list (nat*bytes)) := length (flat_map (@snd nat bytes) due).
Record sound (s : D.sender) (ws : wins) (seen : list nat) (due : list (nat*bytes)) := {
  so_used : D.used s = seen;
  so_live : incl (D.sending s) seen;
  so_init : D.setting s = w_init ws;
  so_size : 16384 <= D.setting s;
  so_total : Z.of_nat (weight due) <= W.total (D.window s) <= w_conn ws;
  so_low : forall j, w_init ws <= win_of ws j;
  so_each : forall i, In i (D.sending s) ->
    D.setting s <= W.credit (D.window s) i <= win_of ws i /\ D.mark s i = false;
  so_due : forall i b, In (i,b) due -> In i seen -> In i (D.sending s);
  so_once : NoDup (map fst due);
  so_fit : Forall (fun p => (length (snd p) <= no_max)%nat) due
}.

Lemma sound_fresh due : (weight due <= 65535)%nat -> NoDup (map fst due) ->
  Forall (fun p => (length (snd p) <= no_max)%nat) due ->
  sound D.fresh send0 [] due.
Proof.
  intros L N F. constructor; cbn; auto; try lia; try contradiction.
  all: try (intros j; unfold win_of; cbn; lia).
  all: try (intros j K; exact K).
  apply Nat2Z.inj_le in L. change (Z.of_nat 65535) with 65535 in L. lia.
Qed.

Lemma fresh_sane : D.sane D.fresh.
Proof. split; [exact D.start_agrees|]. split; [cbn; lia|]. intros i []. Qed.
Lemma in_live i l : existsb (Nat.eqb i) l = true <-> In i l.
Proof. apply D.live_in. Qed.
Lemma keep_other i j l : In j l -> j <> i -> In j (D.without i l).
Proof. intros I N. apply filter_In. split; [exact I|]. now apply negb_true_iff,Nat.eqb_neq. Qed.

Lemma open_sound s ws seen due i : sound s ws seen due -> i <> 0%nat -> ~ In i seen ->
  exists u, D.one_item s (D.Opens i) = D.Fine u /\ sound u ws (i::seen) due.
Proof.
  intros J N I. destruct J. cbn [D.one_item].
  rewrite (proj2 (Nat.eqb_neq _ _) N), so_used0.
  destruct (existsb (Nat.eqb i) seen) eqn:Q; [apply in_live in Q; contradiction|].
  cbn [orb]. eexists. split; [reflexivity|]. constructor;
    cbn [D.used D.sending D.setting D.window D.mark W.put W.total W.credit]; auto.
  - intros j [->|K]; [now left|right; auto].
  - intros j K. destruct (Nat.eqb j i) eqn:Q'; [split; [|reflexivity]; rewrite so_init0; split; [lia|apply so_low0]|].
    apply Nat.eqb_neq in Q'. destruct K as [K|K]; [congruence|auto].
  - intros j b K [->|M]; [now left|right; eauto].
Qed.

Lemma quiet_out s i pl : D.one_item s (out (mkFrame FT_HEADERS 4 i pl)) = D.Fine s.
Proof. destruct s. reflexivity. Qed.

Lemma weight_cons i b due : weight ((i,b)::due) = (length b + weight due)%nat.
Proof. unfold weight. cbn [flat_map snd]. now rewrite length_app. Qed.

Lemma tail_sound s ws seen due i b : sound s ws seen ((i,b)::due) -> In i seen -> i <> 0%nat ->
  b <> [] -> exists u, D.one_item s (out (mkFrame FT_DATA FL_END_STREAM i b)) = D.Fine u /\
    sound u ws seen due.
Proof.
  intros J I Z0 N. destruct J. pose proof (so_due0 i b (or_introl eq_refl) I) as K.
  destruct (so_each0 i K) as [[A B] M]. inversion so_fit0 as [|? ? F1 F2]; subst. cbn [snd] in F1.
  inversion so_once0 as [|? ? X Y]; subst.
  rewrite weight_cons in so_total0. unfold no_max in F1.
  unfold out,head. cbn [f_type f_flags f_payload f_sid].
  assert (H : Z.of_nat (length b) <= 16384).
  { apply Nat2Z.inj_le in F1. change (Z.of_nat 16384) with 16384 in F1. exact F1. }
  cbn [D.one_item]. change (D.closes _ _) with false. cbv iota.
  change (D.observed _ _ _) with [HFH2FlowHistory.Payload (Z.to_nat (Z.of_nat i)) b true].
  rewrite Nat2Z.id. cbn [D.audit]. rewrite M. cbn [negb andb D.stepb].
  rewrite (proj2 (Nat.eqb_neq _ _) Z0),(proj2 (in_live _ _) K).
  rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia.
  rewrite orb_true_r. cbn [negb andb D.after D.finishes].
  eexists. split; [reflexivity|].
  constructor; cbn [D.used D.sending D.setting D.window D.mark W.debit W.put W.total W.credit]; auto.
  - now apply D.without_incl.
  - lia.
  - intros j L. apply filter_In in L as [L Q]. apply negb_true_iff in Q.
    destruct (so_each0 j L) as [R T]. unfold D.track. cbn [W.debit W.put W.credit].
    rewrite Q. split; [exact R|]. apply D.owes_positive. lia.
  - intros j c L P. apply keep_other; [eauto using in_cons|]. intros ->.
    apply X. now apply (in_map fst) in L.
Qed.
Lemma bare_sound s ws seen due i fs : sound s ws seen ((i,[])::due) ->
  exists u, D.one_item s (out (h2_head i fs [])) = D.Fine u /\ sound u ws seen due.
Proof.
  intros J. destruct J. inversion so_fit0; subst. inversion so_once0 as [|? ? X Y]; subst.
  rewrite weight_cons in so_total0. unfold out,head,h2_head.
  cbn [f_type f_flags f_payload f_sid D.one_item]. change (D.closes _ _) with true. cbv iota.
  cbn [E.sid]. rewrite Nat2Z.id. eexists. split; [reflexivity|].
  constructor; cbn [D.used D.sending D.setting D.window D.mark]; auto.
  - now apply D.without_incl.
  - intros j L. apply filter_In in L as [L _]. auto.
  - intros j c L P. apply keep_other; [eauto using in_cons|]. intros ->.
    apply X. now apply (in_map fst) in L.
Qed.
Lemma block_sound s ws seen due i fs b : sound s ws seen ((i,b)::due) -> In i seen -> i <> 0%nat ->
  exists u, D.run s (map out (h2_block i fs b)) = D.Fine u /\ sound u ws seen due.
Proof.
  intros J I Z0. destruct b as [|x b].
  - destruct (bare_sound _ _ _ _ _ fs J) as (u & R & K). exists u. cbn [h2_block h2_tail map D.run].
    unfold h2_block. cbn [h2_tail map D.run]. now rewrite R.
  - destruct (tail_sound _ _ _ _ _ _ J I Z0 ltac:(discriminate)) as (u & R & K).
    exists u. unfold h2_block. cbn [h2_tail map D.run].
    unfold h2_head. rewrite quiet_out. now rewrite R.
Qed.

(** ** Frames of the peer *)

Definition resizes (ps : list (Z*Z)) :=
  flat_map (fun p => if fst p =? 4 then [HFH2FlowHistory.Resize (snd p)] else []) ps.
Lemma same_parameters x : HFH2Control.parameters x = parse_settings x.
Proof.
  enough (forall n x, (length x <= n)%nat -> HFH2Control.parameters x = parse_settings x) by eauto.
  clear. intros n. induction n as [|n IH]; intros x L; [destruct x; [reflexivity|cbn in L; lia]|].
  destruct x as [|a [|b [|c [|d [|e [|f x]]]]]]; try reflexivity.
  cbn [HFH2Control.parameters parse_settings]. rewrite (IH x) by (cbn in L; lia).
  destruct (parse_settings x); [|reflexivity]. repeat f_equal;
    unfold HFH2Control.u16,HFH2Control.u32,HFH2Control.u24,HFH2Control.u16,HFH2Control.u8,be16z,be32z,bz,bnat; lia.
Qed.
Lemma one_setting st k v st' : apply_one st (k,v) = SOk st' ->
  if k =? 4 then s_window st' = v /\ v <= max_window else s_window st' = s_window st.
Proof.
  unfold apply_one,SET_HEADER_TABLE_SIZE,SET_ENABLE_PUSH,SET_MAX_CONCURRENT_STREAMS,
    SET_INITIAL_WINDOW_SIZE,SET_MAX_FRAME_SIZE,SET_MAX_HEADER_LIST_SIZE.
  destruct (k =? 4) eqn:K.
  - apply Z.eqb_eq in K. subst k. cbn [Z.eqb].
    change (4 =? 1) with false. change (4 =? 2) with false. change (4 =? 3) with false. cbv iota.
    destruct (v <=? max_window) eqn:V; [|discriminate]. intros [= <-]. apply Z.leb_le in V. auto.
  - repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
      intros [= <-]; reflexivity.
Qed.

Lemma resize_audit live ps : forall w old m st st',
  apply_all st ps = SOk st' -> s_window st = old -> 0 <= old ->
  (forall i, In i live -> old <= W.credit w i /\ m i = false) ->
  D.audit live w old m (resizes ps) = None \/
  exists v n, D.audit live w old m (resizes ps) = Some (v,s_window st',n) /\
    W.total v = W.total w /\
    forall i, In i live -> W.credit v i = W.credit w i + (s_window st' - old) /\ n i = false.
Proof.
  induction ps as [|[k v] ps IH]; intros w old m st st' A O P C; cbn [apply_all resizes flat_map] in *.
  - injection A as ->. rewrite O. right. exists w,m. split; [reflexivity|]. split; [reflexivity|].
    intros i I. destruct (C i I). split; [lia|assumption].
  - destruct (apply_one st (k,v)) as [t|] eqn:T; [|discriminate]. apply one_setting in T.
    fold (resizes ps). cbn [fst snd]. destruct (k =? 4); [|eapply IH; eauto; congruence].
    destruct T as [T V]. cbn [app D.audit andb].
    destruct (D.stepb live w old (HFH2FlowHistory.Resize v)) eqn:S; [|now left].
    cbn [D.stepb] in S. rewrite !andb_true_iff,!Z.leb_le in S. destruct S as [[S _] _].
    cbn [D.after]. destruct (IH (HFH2Credit.adjust w old v) v
      (D.track m (HFH2Credit.adjust w old v)) t st' A T S) as [R|(x & n & R & Q & G)].
    + intros i I. destruct (C i I) as [L M]. cbn [HFH2Credit.adjust W.credit].
      split; [lia|]. unfold D.track,D.owes. rewrite M,andb_false_r,orb_false_r. apply Z.ltb_ge.
      cbn. lia.
    + now left.
    + right. exists x,n. split; [exact R|]. split; [exact Q|]. intros i I.
      destruct (G i I) as [G1 G2]. split; [|exact G2]. rewrite G1. cbn. lia.
Qed.

Lemma last_window x : forall st l st' acc,
  parse_settings x = Some l -> apply_all st l = SOk st' ->
  (forall n, acc = Some n -> s_window st = Z.of_nat n) ->
  match initial_in x acc with
  | Some n => s_window st' = Z.of_nat n
  | None => s_window st' = s_window st end.
Proof.
  enough (G : forall k x, (length x <= k)%nat -> forall st l st' acc,
    parse_settings x = Some l -> apply_all st l = SOk st' ->
    (forall n, acc = Some n -> s_window st = Z.of_nat n) ->
    match initial_in x acc with
    | Some n => s_window st' = Z.of_nat n
    | None => s_window st' = s_window st end) by exact (G _ x (le_n _)).
  clear x. intros k. induction k as [|k IH]; intros x L st l st' acc P A C.
  { destruct x; [|cbn in L; lia]. injection P as <-. injection A as <-. cbn.
    destruct acc; auto. }
  destruct x as [|a [|b [|c [|d [|e [|f x]]]]]]; try discriminate.
  { injection P as <-. injection A as <-. cbn. destruct acc; auto. }
  cbn [parse_settings] in P. destruct (parse_settings x) as [r|] eqn:R; [|discriminate].
  injection P as <-. cbn [apply_all] in A.
  destruct (apply_one st _) as [t|] eqn:T; [|discriminate]. apply one_setting in T.
  cbn [initial_in].
  assert (Q : (be16z a b =? 4) = (Byte.to_nat a * 256 + Byte.to_nat b =? 4)%nat).
  { unfold be16z,bz. destruct (_ =? 4)%nat eqn:Q; [apply Nat.eqb_eq in Q; apply Z.eqb_eq; lia|].
    apply Nat.eqb_neq in Q. apply Z.eqb_neq. lia. }
  rewrite <- Q. destruct (be16z a b =? 4).
  - destruct T as [T V].
    assert (N : s_window t = Z.of_nat (be32 [c;d;e;f])).
    { rewrite T. cbn [be32]. rewrite <- number_31. unfold HFH2Control.stream_id.
      replace (HFH2Control.u32 c d e f) with (be32z c d e f)
        by (unfold HFH2Control.u32,HFH2Control.u24,HFH2Control.u16,HFH2Control.u8,be32z,bz,bnat; lia).
      symmetry. apply Z.mod_small. unfold max_window in V. split; [|lia].
      unfold be32z,bz. lia. }
    pose proof (IH x ltac:(cbn in L; lia) t r st' (Some (be32 [c;d;e;f])) R A) as G.
    destruct (initial_in x _) eqn:I; [apply G; intros m [= <-]; exact N|].
    exfalso. clear -I. revert I. generalize (be32 [c;d;e;f]).
    enough (G : forall k x n, (length x <= k)%nat -> initial_in x (Some n) <> None) by (intros m; exact (G _ x m (le_n _))).
    clear. induction k as [|k IH]; intros x n L; destruct x as [|a [|b [|c [|d [|e [|f x]]]]]];
      cbn [initial_in]; try discriminate; [cbn in L; lia|].
    destruct (_ =? _)%nat; apply IH; cbn in L; lia.
  - rewrite <- T. apply (IH x ltac:(cbn in L; lia) t r st' acc R A). intros n E. rewrite T. auto.
Qed.

Lemma win_wset c l i v d j :
  win_of (mkWins c (wset l i v) d) j = if Nat.eqb j i then v else win_of (mkWins c l d) j.
Proof.
  unfold win_of. cbn [w_streams w_init]. induction l as [|[k u] l IH]; cbn [wset wget].
  - rewrite (Nat.eqb_sym i j). reflexivity.
  - destruct (Nat.eqb k i) eqn:Q; cbn [wget].
    + apply Nat.eqb_eq in Q. subst k. rewrite (Nat.eqb_sym i j). now destruct (Nat.eqb j i).
    + destruct (Nat.eqb k j) eqn:R; [|exact IH]. apply Nat.eqb_eq in R. subst k. now rewrite Q.
Qed.
Lemma of_nat_eqb a b : (Z.of_nat a =? Z.of_nat b) = Nat.eqb a b.
Proof.
  destruct (Nat.eqb a b) eqn:Q; [apply Nat.eqb_eq in Q; subst; apply Z.eqb_refl|].
  apply Nat.eqb_neq in Q. apply Z.eqb_neq. lia.
Qed.

Lemma odd_of_nat n : Nat.odd n = Z.odd (Z.of_nat n).
Proof.
  induction n as [|n IH]; [reflexivity|].
  rewrite Nat2Z.inj_succ,Z.odd_succ,Nat.odd_succ,<- Nat.negb_odd,<- Z.negb_odd. now f_equal.
Qed.
Lemma never_ignored p fl f fl' : flow_frame p fl f <> (VIgnore,fl').
Proof.
  unfold flow_frame. destruct (Nat.eqb _ _).
  - destruct (credit _ _ _) as [v w] eqn:C. intros [= -> _]. unfold credit in C.
    destruct (Nat.eqb _ _); destruct (Z.leb _ _); discriminate.
  - destruct (_ && _).
    + destruct (initial_in _ _); [|discriminate]. unfold settings_window_verdict.
      destruct (Z.leb _ _); [|discriminate]. destruct (set_initial _ _) as [v w] eqn:C.
      intros [= -> _]. unfold set_initial in C. destruct (any_over _); discriminate.
    + destruct (flow_step _ _ _) as [v w] eqn:C. intros [= -> _]. unfold flow_step,recv_flow in C.
      destruct (flow_controlled _); [|discriminate].
      destruct (andb _ _); [discriminate|]. destruct (fp_strict p); [destruct (fp_strict_conn p)|]; discriminate.
Qed.

Lemma checked_size f : frame_check no_max f = VAccept -> Nat.ltb no_max (length (f_payload f)) = false.
Proof.
  unfold frame_check. destruct (Nat.ltb _ _); [|reflexivity]. unfold size_verdict.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.
Lemma headers_stream f : frame_check no_max f = VAccept -> f_type f = FT_HEADERS -> f_sid f <> 0%nat.
Proof.
  intros C T Z0. pose proof (checked_size _ C) as L. unfold frame_check in C.
  rewrite L,T,Z0 in C. discriminate.
Qed.

Definition goes_on s ws' seen due x := D.one_item s x = D.PeerFault \/
  exists u, D.one_item s x = D.Fine u /\ sound u ws' seen due.

Lemma settings_in s ws seen due f st st' ws' a : sound s ws seen due ->
  f_type f = FT_SETTINGS -> has_flag (f_flags f) FL_ACK = false ->
  recv_settings st f = (SOk st',a) -> s_window st = w_init ws -> 16384 <= s_window st' ->
  match initial_in (f_payload f) None with
  | None => ws' = ws
  | Some n => set_initial (Z.of_nat n) ws = (VAccept,ws') end ->
  goes_on s ws' seen due (got f) /\ s_window st' = w_init ws'.
Proof.
  intros J T K R O B G. unfold recv_settings in R. rewrite K in R.
  destruct (parse_settings (f_payload f)) as [l|] eqn:P; [|discriminate].
  destruct (apply_all st l) as [t|] eqn:A; [|discriminate]. injection R as -> _.
  pose proof (last_window _ _ _ _ None P A ltac:(discriminate)) as L.
  assert (M : w_init ws' = s_window st' /\ w_conn ws' = w_conn ws /\
              forall j, win_of ws' j = win_of ws j + (s_window st' - w_init ws)).
  { destruct (initial_in _ _) as [n|].
    - rewrite L. split; [|split]; [| |intros j; now apply set_initial_moves_every_stream];
        unfold set_initial in G; destruct (any_over _); try discriminate; now injection G as <-.
    - subst ws'. repeat split; try congruence. intros j. lia. }
  clear G L. destruct M as (M1 & M2 & M3). split; [|congruence]. destruct J.
  assert (S : D.one_item s (got f) = match D.audit (D.sending s) (D.window s) (D.setting s) (D.mark s) (resizes l) with
    | Some (v,new,n) => D.Fine (D.Sender (D.sending s) (D.used s) v new n) | None => D.PeerFault end).
  { unfold got,head. rewrite T. cbn [D.one_item]. change (D.closes _ _) with false. cbv iota.
    replace (D.observed _ _ _) with (resizes l).
    - assert (Q : Forall (fun e => exists z, e = HFH2FlowHistory.Resize z) (resizes l)).
      { clear. induction l as [|[k v] l IH]; [constructor|]. cbn [resizes flat_map fst snd].
        destruct (k =? 4); [constructor; [eauto|exact IH]|exact IH]. }
      destruct Q as [|e es [z ->] Q]; [reflexivity|]. destruct Q as [|e es [y ->] Q]; reflexivity.
    - cbn [D.observed E.kind]. unfold E.ack,E.flag. cbn [E.bits E.kind].
      change (Z.of_nat FT_SETTINGS) with 4. cbn [Z.eqb E.mask andb].
      change (4 =? 8) with false. change (4 =? 4) with true. cbn [andb].
      rewrite Z.land_spec,Z.bit0_odd. unfold has_flag,FL_ACK in K. rewrite Nat.div_1_r in K.
      rewrite <- odd_of_nat,K. cbn [andb negb]. now rewrite same_parameters,P. }
  unfold goes_on. rewrite S.
  destruct (resize_audit (D.sending s) l (D.window s) (D.setting s) (D.mark s) st st' A)
    as [Q|(v & n & Q & X & Y)]; [congruence|lia| |rewrite Q; now left|].
  - intros i I. destruct (so_each0 i I). split; [lia|assumption].
  - rewrite Q. right. eexists. split; [reflexivity|].
    constructor; cbn [D.used D.sending D.setting D.window D.mark]; auto; try congruence.
    + intros j. rewrite M1,M3. specialize (so_low0 j). lia.
    + intros i I. destruct (Y i I) as [Y1 Y2]. destruct (so_each0 i I). split; [|exact Y2].
      rewrite Y1,M3. lia.
Qed.

Lemma update_in s ws seen due f ws' : sound s ws seen due ->
  f_type f = FT_WINDOW_UPDATE -> length (f_payload f) = 4%nat -> be32 (f_payload f) <> 0%nat ->
  credit ws (f_sid f) (be32 (f_payload f)) = (VAccept,ws') ->
  goes_on s ws' seen due (got f) /\ w_init ws' = w_init ws.
Proof.
  destruct f as [t g i pl]. cbn [f_type f_payload f_sid]. intros J -> L N C.
  destruct pl as [|a [|b [|c [|d [|]]]]]; try discriminate. cbn [be32] in N,C. clear L.
  assert (P : 0 < Z.of_nat (be31 a b c d)) by lia.
  remember (Z.of_nat (be31 a b c d)) as n eqn:Q. rewrite <- number_31 in Q.
  unfold credit in C. replace (Z.of_nat (be31 a b c d)) with n in C by now rewrite Q,number_31.
  destruct J. unfold goes_on,got,head. cbn [f_type f_flags f_payload f_sid D.one_item].
  change (D.closes _ _) with false. cbv iota.
  change (D.observed _ _ _) with [HFH2FlowHistory.Increase (Z.to_nat (Z.of_nat i)) (HFH2Control.stream_id a b c d)].
  rewrite Nat2Z.id, <- Q. clear Q N.
  destruct i as [|i].
  - cbn [Nat.eqb] in C. destruct (_ <=? _) eqn:V; [|discriminate]. injection C as <-.
    split; [|reflexivity]. cbn [D.spoils filter D.relevant D.live_or_connection Nat.eqb orb D.audit andb].
    destruct (D.stepb _ _ _ _); [|now left]. cbn [D.after Nat.eqb]. right. eexists. split; [reflexivity|].
    constructor; cbn [D.used D.sending D.setting D.window D.mark w_init w_conn W.total W.credit]; auto; [lia|].
    intros j I. destruct (so_each0 j I) as [A B]. split; [exact A|]. unfold D.track. cbn [W.credit].
    apply D.owes_positive. lia.
  - cbn [Nat.eqb] in C. fold (win_of ws (S i)) in C.
    destruct (_ <=? _) eqn:V; [|discriminate]. apply Z.leb_le in V. injection C as <-.
    split; [|reflexivity].
    assert (LOW : forall j, w_init ws <= win_of (mkWins (w_conn ws) (wset (w_streams ws) (S i) (win_of ws (S i) + n)) (w_init ws)) j).
    { intros j. rewrite win_wset. destruct (Nat.eqb j (S i)); [|exact (so_low0 j)].
      specialize (so_low0 (S i)). lia. }
    assert (HI : forall j, win_of ws j <= win_of (mkWins (w_conn ws) (wset (w_streams ws) (S i) (win_of ws (S i) + n)) (w_init ws)) j).
    { intros j. rewrite win_wset. destruct (Nat.eqb j (S i)) eqn:R; [apply Nat.eqb_eq in R; subst j; lia|].
      unfold win_of at 2. cbn [w_streams w_init]. unfold win_of. lia. }
    assert (SP : D.spoils (D.window s) (D.sending s) (HFH2FlowHistory.Increase (S i) n) = false).
    { cbn [D.spoils]. destruct (existsb _ _) eqn:I; [|reflexivity]. apply in_live in I.
      destruct (so_each0 _ I) as [A _]. unfold W.apply_update. cbn [Nat.eqb andb].
      rewrite (proj2 (Z.eqb_neq n 0)) by lia.
      rewrite (proj2 (Z.ltb_ge _ _)); [reflexivity|].
      change HFH2ControlSettings.max_window with max_window. lia. }
    rewrite SP. cbn [filter D.relevant]. unfold D.live_or_connection. cbn [Nat.eqb orb].
    destruct (existsb _ _) eqn:I; cbn [D.audit andb].
    + destruct (D.stepb _ _ _ _); [|now left]. cbn [D.after Nat.eqb]. right. eexists. split; [reflexivity|].
      constructor; cbn [D.used D.sending D.setting D.window D.mark w_init w_conn W.put W.total W.credit]; auto.
      intros j K. destruct (so_each0 j K) as [A B]. unfold D.track. cbn [W.put W.credit].
      rewrite win_wset. destruct (Nat.eqb j (S i)) eqn:R.
      * apply Nat.eqb_eq in R. subst j. split; [lia|]. apply D.owes_positive. lia.
      * split; [exact A|]. apply D.owes_positive. lia.
    + right. eexists. split; [reflexivity|].
      constructor; cbn [D.used D.sending D.setting D.window D.mark w_init w_conn]; auto.
      intros j K. destruct (so_each0 j K) as [A B]. split; [|exact B]. specialize (HI j). lia.
Qed.

(** Any frame that REF's receiving pass takes. *)
Definition acked st f := fst (if (f_type f =? FT_SETTINGS)%nat then recv_settings st f
  else (SOk st, if (f_type f =? FT_PING)%nat then ping_reaction f else None)).
Lemma frame_in s fl fl' seen due f st st' : sound s (fl_send fl) seen due ->
  frame_check no_max f = VAccept -> f_type f <> FT_RST_STREAM ->
  flow_frame fp_tight fl f = (VAccept,fl') ->
  acked st f = SOk st' -> s_window st = w_init (fl_send fl) -> 16384 <= s_window st' ->
  goes_on s (fl_send fl') seen due (got f) /\ s_window st' = w_init (fl_send fl').
Proof.
  intros J C N F A O B. unfold acked in A. unfold flow_frame in F.
  destruct (Nat.eqb (f_type f) FT_WINDOW_UPDATE) eqn:U.
  { apply Nat.eqb_eq in U. rewrite U in A. change (SOk st = SOk st') in A. injection A as <-.
    pose proof (checked_size _ C) as SZ. unfold frame_check in C. rewrite SZ,U in C.
    change ((if negb (Nat.eqb (length (f_payload f)) 4) then VConnErr FRAME_SIZE_ERROR
      else if Nat.eqb (be32 (f_payload f)) 0 then
        if Nat.eqb (f_sid f) 0 then VConnErr PROTOCOL_ERROR else VStreamErr (f_sid f) PROTOCOL_ERROR
      else VAccept) = VAccept) in C.
    destruct (Nat.eqb (length (f_payload f)) 4) eqn:L; [|discriminate]. cbn [negb] in C.
    destruct (Nat.eqb (be32 (f_payload f)) 0) eqn:Z0; [destruct (Nat.eqb (f_sid f) 0); discriminate|].
    apply Nat.eqb_eq in L. apply Nat.eqb_neq in Z0.
    destruct (credit _ _ _) as [v s'] eqn:Q. injection F as -> <-. cbn [fl_send].
    destruct (update_in _ _ _ _ _ _ J U L Z0 Q) as [G W0]. split; [exact G|]. now rewrite W0. }
  destruct (Nat.eqb (f_type f) FT_SETTINGS) eqn:T.
  - apply Nat.eqb_eq in T. destruct (has_flag _ _) eqn:K; cbn [andb negb] in F.
    + unfold recv_settings in A. rewrite K in A. injection A as <-.
      unfold flow_step in F. rewrite T in F. cbn in F. injection F as <-. cbn [fl_send].
      split; [|exact O]. right. exists s. split; [|exact J].
      unfold got,head. rewrite T. destruct s. cbn [D.one_item]. change (D.closes _ _) with false. cbv iota.
      cbn [D.observed E.kind]. unfold E.ack,E.flag. cbn [E.bits E.kind].
      change (Z.of_nat FT_SETTINGS) with 4. cbn [Z.eqb E.mask andb].
      change (4 =? 8) with false. change (4 =? 4) with true. cbn [andb].
      rewrite Z.land_spec,Z.bit0_odd. unfold has_flag,FL_ACK in K. rewrite Nat.div_1_r in K.
      rewrite <- odd_of_nat,K. reflexivity.
    + destruct (recv_settings st f) as [v a] eqn:R. cbn [fst] in A. subst v.
      eapply settings_in; eauto. destruct (initial_in _ _) as [n|]; [|now injection F as <-].
      destruct (settings_window_verdict n); try discriminate.
      destruct (set_initial _ _) as [v s'].
      injection F as V F2. now rewrite V,<- F2.
  - cbn [andb] in F. destruct (flow_step _ _ _) as [v r]. injection F as _ <-. cbn [fl_send].
    cbn [fst] in A. injection A as <-. split; [|exact O]. right. exists s. split; [|exact J].
    apply Nat.eqb_neq in U,T. unfold got,head. destruct s.
    cbn [D.one_item]. unfold D.closes. cbn [E.kind].
    rewrite (proj2 (Z.eqb_neq _ _)) by (unfold FT_RST_STREAM in N; lia). cbn [orb].
    cbn [D.observed E.kind].
    rewrite (proj2 (Z.eqb_neq _ 8)) by (unfold FT_WINDOW_UPDATE in U; lia).
    rewrite (proj2 (Z.eqb_neq _ 4)) by (unfold FT_SETTINGS in T; lia). reflexivity.
Qed.

(** ** The server's log

    A stream is opened by the first HEADERS frame of the peer on it. A
    reply is written after its request, all at once with respect to what
    is processed. Control replies may go anywhere. The log may stop at
    any point, and what then still arrives is not answered. *)
Definition opening (seen : list nat) f :=
  (f_type f =? FT_HEADERS)%nat && negb (existsb (Nat.eqb (f_sid f)) seen).
Definition noted seen f := if opening seen f then f_sid f :: seen else seen.
Inductive served : list nat -> list frame -> list (nat * bytes * bytes) -> list D.item -> Prop :=
| ServedEnd seen gs rs t : Forall calm t -> served seen gs rs t
| ServedIn seen f gs rs l : served (noted seen f) gs rs l ->
    served seen (f::gs) rs ((if opening seen f then [D.Opens (f_sid f)] else []) ++ got f :: l)
| ServedControl seen gs rs l f : control f ->
    served seen gs rs l -> served seen gs rs (out f :: l)
| ServedReply seen gs rs l i c b : In i seen -> served seen gs rs l ->
    served seen gs ((i,c,b)::rs) (map out (h2_block i [st_ c] b) ++ l).

Definition bodies (rs : list (nat*bytes*bytes)) := map (fun r => (fst (fst r),snd r)) rs.
Definition fine_end s l := D.run s l <> D.Breach /\ D.run s l <> D.BadLog.
Lemma fine_cons s x l u : D.one_item s x = D.Fine u -> fine_end u l -> fine_end s (x::l).
Proof. unfold fine_end. cbn [D.run]. now intros ->. Qed.
Lemma fine_app s a l u : D.run s a = D.Fine u -> fine_end u l -> fine_end s (a++l).
Proof. unfold fine_end. rewrite D.run_app. now intros ->. Qed.
Lemma fine_on s ws seen due x l : goes_on s ws seen due x ->
  (forall u, sound u ws seen due -> fine_end u l) -> fine_end s (x::l).
Proof.
  intros [P|(u & P & J)] G; [unfold fine_end; cbn [D.run]; rewrite P; split; discriminate|].
  eapply fine_cons; eauto.
Qed.

Lemma served_sound seen gs rs l : served seen gs rs l ->
  forall s fl st r o, sound s (fl_send fl) seen (bodies rs) -> ~ In 0%nat seen ->
  Forall (fun f => frame_check no_max f = VAccept /\ f_type f <> FT_RST_STREAM) gs ->
  flow_run fp_tight fl gs = (o,[],None) -> h2_acks st gs = Some r ->
  s_window st = w_init (fl_send fl) -> fine_end s l.
Proof.
  induction 1 as [seen gs rs t T|seen f gs rs l _ IH|seen gs rs l f T _ IH|seen gs rs l i c b I _ IH];
    intros s fl st r o J Z0 C F A O.
  - now apply blameless.
  - inversion C as [|? ? [C1 C2] C3]; subst. cbn [flow_run] in F.
    destruct (flow_frame fp_tight fl f) as [v fl'] eqn:Q.
    assert (v = VAccept /\ exists o', flow_run fp_tight fl' gs = (o',[],None)) as [-> [o' F']].
    { destruct v; try discriminate; destruct (flow_run _ _ _) as [[o1 e1] z1]; try discriminate;
        injection F as _ F1 F2; subst; eauto.
      exfalso. eapply never_ignored; eauto. }
    cbn [h2_acks] in A.
    destruct (if (f_type f =? FT_SETTINGS)%nat then recv_settings st f
      else (SOk st, if (f_type f =? FT_PING)%nat then ping_reaction f else None)) as [v a] eqn:R in A.
    assert (R' : acked st f = v) by (unfold acked; now rewrite R).
    destruct v as [st'|]; [|discriminate].
    destruct (_ && _) eqn:B in A; [|discriminate]. apply andb_true_iff in B as [B _]. apply Z.leb_le in B.
    destruct (h2_acks st' gs) as [r'|] eqn:A'; [|discriminate].
    assert (G : forall s seen', sound s (fl_send fl) seen' (bodies rs) -> seen' = noted seen f ->
                fine_end s (got f :: l)).
    { intros u seen' J' ->. destruct (frame_in _ _ _ _ _ _ _ _ J' C1 C2 Q R' O B) as [K O'].
      eapply fine_on; [exact K|]. intros u' J''. eapply IH; eauto.
      unfold noted. destruct (opening seen f) eqn:X; [|exact Z0]. intros [X'|X']; [|contradiction].
      apply andb_true_iff in X as [X _]. apply Nat.eqb_eq in X. eapply headers_stream; eauto. }
    destruct (opening seen f) eqn:X; [|eapply G; [exact J|unfold noted; now rewrite X]].
    assert (N : f_sid f <> 0%nat /\ ~ In (f_sid f) seen).
    { apply andb_true_iff in X as [X Y]. apply Nat.eqb_eq in X. split.
      - now apply headers_stream.
      - intros Y'. apply in_live in Y'. rewrite Y' in Y. discriminate. }
    destruct (open_sound _ _ _ _ _ J (proj1 N) (proj2 N)) as (u & U & K).
    cbn [app]. eapply fine_cons; [exact U|]. eapply G; [exact K|]. unfold noted. now rewrite X.
  - eapply fine_cons; [now apply control_out|]. eapply IH; eauto.
  - destruct (block_sound _ _ _ _ _ [st_ c] _ J I) as (u & U & K); [intros E0; cbn [fst] in E0; subst i; contradiction|].
    eapply fine_app; [exact U|]. eapply IH; eauto.
Qed.

Lemma scan_clean fs gs : forall cs, scan no_max cs fs = (gs,[],None) ->
  Forall (fun f => frame_check no_max f = VAccept) gs /\ incl gs fs.
Proof.
  revert gs. induction fs as [|f fs IH]; intros gs cs S; cbn [scan] in S.
  - injection S as <-. split; [constructor|]. intros x X. exact X.
  - destruct (cont_step cs f) as [t|]; [|discriminate].
    destruct (frame_check no_max f) eqn:C; try discriminate.
    + destruct (scan no_max t fs) as [[a se] e] eqn:Q. injection S as <- -> ->.
      destruct (IH _ _ Q) as [A B]. split; [now constructor|].
      intros x [->|X]; [now left|right; auto].
    + destruct (IH _ _ S) as [A B]. split; [exact A|]. intros x X. right. auto.
    + destruct (scan no_max t fs) as [[a se] err]. discriminate.
Qed.

(** One END_STREAM for each assembled message, so one reply at most. *)
Lemma ends_app a b : h2_ends (a ++ b) = h2_ends a ++ h2_ends b.
Proof. unfold h2_ends. apply flat_map_app. Qed.
Lemma ends_of i us : filter (Nat.eqb i) (h2_ends us) = h2_ends (of_stream i us).
Proof.
  unfold h2_ends,of_stream. induction us as [|u us IH]; [reflexivity|].
  cbn [flat_map filter]. rewrite filter_app,IH. destruct u as [b|s d [|]|s t]; cbn [unit_sid_is];
    rewrite ?(Nat.eqb_sym (b_sid b)),?(Nat.eqb_sym s);
    try (destruct (b_end_stream b) eqn:E); cbn [filter];
    try (destruct (Nat.eqb i _) eqn:Q); cbn [flat_map app filter]; rewrite ?E; reflexivity.
Qed.
Lemma tail_ends hd us : forall acc m, asm_tail hd acc us = AOk m -> (length (h2_ends us) <= 1)%nat.
Proof.
  unfold h2_ends. induction us as [|u us IH]; intros acc m A; cbn [asm_tail flat_map] in *; [discriminate|].
  destruct u as [b|s d es|s t].
  - destruct (b_end_stream b); [|discriminate]. destruct us; [cbn; lia|discriminate].
  - destruct es; [destruct us; [cbn; lia|discriminate]|]. eapply IH; eauto.
  - eapply IH; eauto.
Qed.
Lemma one_end i us m : assemble i us = AOk m -> (length (h2_ends (of_stream i us)) <= 1)%nat.
Proof.
  unfold assemble. destruct (of_stream i us) as [|[b|s d es|s t] rest]; try discriminate.
  unfold h2_ends. cbn [flat_map]. destruct (b_end_stream b).
  - destruct rest; [cbn; lia|discriminate].
  - intros A. eapply (tail_ends _ rest); eauto.
Qed.
Lemma once_each l : (forall i, In i l -> (length (filter (Nat.eqb i) l) <= 1)%nat) -> NoDup l.
Proof.
  induction l as [|x l IH]; intros H; [constructor|]. constructor.
  - intros I. specialize (H x (or_introl eq_refl)). cbn [filter] in H. rewrite Nat.eqb_refl in H.
    assert (J : In x (filter (Nat.eqb x) l)) by (apply filter_In; split; [exact I|apply Nat.eqb_refl]).
    destruct (filter (Nat.eqb x) l); [contradiction|cbn in H; lia].
  - apply IH. intros i I. specialize (H i (or_intror I)). cbn [filter] in H.
    destruct (Nat.eqb i x); cbn [length] in H; lia.
Qed.
Lemma requests_once {A} (a : nat -> list Spec.field * list bytes * list Spec.field -> option A) us hs ps :
  Forall2 (message_at a us hs) (h2_ends us) ps -> NoDup (map fst ps).
Proof.
  intros F. assert (Q : map fst ps = h2_ends us).
  { clear - F. induction F as [|i p l ps (m & hd & tr & E & _) _ IH]; [reflexivity|]. cbn [map]. now rewrite E,IH. }
  rewrite Q. apply once_each. intros i I. rewrite ends_of.
  apply In_nth_error in I as [n N].
  assert (X : exists p, message_at a us hs i p).
  { clear Q. revert n N. induction F as [|j p l ps M _ IH]; intros [|n] N; try discriminate; [injection N as ->|]; eauto. }
  destruct X as (p & m & hd & tr & _ & X & _). eapply one_end; eauto.
Qed.

Lemma sent_fit r i fs b w : sent_frames r (h2_block i fs b) w -> (length b <= no_max)%nat.
Proof.
  intros (_ & S & _). destruct (scan_clean _ _ _ S) as [A _]. destruct b as [|x b]; [cbn; lia|].
  rewrite Forall_forall in A. specialize (A _ (or_intror (or_introl eq_refl))).
  apply checked_size in A. now apply Nat.ltb_ge in A.
Qed.

Definition plan (p : nat * H2Msg.h2req) :=
  (fst p,fst (h2_result (snd p)),snd (h2_result (snd p))).
Definition reply_wire (r : nat * bytes * bytes) :=
  flat_map h2_wire (h2_block (fst (fst r)) [st_ (snd (fst r))] (snd r)).
Theorem server_complies x ack y : h2_serve x = Some (ack,y) ->
  exists gs qs, h2_scan RServer [] x = Some gs /\ received RServer [] h2_req x ack qs /\
    y = flat_map reply_wire (map plan qs) /\
    forall l, served [] gs (map plan qs) l -> D.sender_complies D.fresh l.
Proof.
  intros S. pose proof S as V. unfold h2_serve in V.
  destruct (h2_receive _ _ _ _) as [[a qs]|] eqn:R; [|discriminate].
  destruct (Nat.leb _ _) eqn:L; [|discriminate]. apply Nat.leb_le in L.
  destruct (h2_map h2_reply qs) as [ws|] eqn:M; [|discriminate]. injection V as -> <-.
  apply receive_exact in R. pose proof R as (gs & us & hs & st & C & A & G & _ & F).
  exists gs,qs. split; [now apply scan_checked|]. split; [exact R|].
  apply collected in M.
  assert (K : Forall2 (fun p w => w = reply_wire (plan p) /\ (length (snd (h2_result (snd p))) <= no_max)%nat) qs ws).
  { clear - M. induction M as [|[i q] w qs ws H _ IH]; constructor; [|exact IH].
    apply reply_checked in H. unfold answered in H. unfold reply_wire,plan. cbn [fst snd].
    destruct (h2_result q) as [c b]. cbn [fst snd]. destruct H as (_ & _ & H & _).
    split; [exact (proj2 (proj2 H))|eapply sent_fit; eauto]. }
  split.
  { clear - K. induction K as [|p w qs ws [-> _] _ IH]; [reflexivity|]. cbn. now rewrite IH. }
  intros l SV. split; [exact fresh_sane|].
  destruct C as (u & fs & c & o & _ & _ & _ & P & Q & _ & FL).
  destruct (scan_clean _ _ _ Q) as [C1 C2].
  eapply (served_sound _ _ _ _ SV D.fresh (flow0 fp_tight) s_default); eauto.
  - cbn [flow0 fl_send].
    assert (B1 : bodies (map plan qs) = map (fun p => (fst p,snd (h2_result (snd p)))) qs).
    { unfold bodies. now rewrite map_map. }
    rewrite B1. apply sound_fresh.
    + unfold weight. rewrite flat_map_concat_map,map_map,<- flat_map_concat_map. exact L.
    + rewrite map_map. cbn [fst]. eapply requests_once; eauto.
    + clear - K. induction K as [|p w qs ws [_ H] _ IH]; constructor; auto.
  - rewrite Forall_forall in C1 |- *. intros f I. split; [auto|].
    apply C2 in I. rewrite forallb_forall in P. specialize (P _ I). unfold h2_supported in P.
    intros T. rewrite T in P. rewrite orb_true_r in P. discriminate.
Qed.

(** ** The client's log

    A batch goes out before anything is read: a HEADERS frame opens each
    stream, then the bodies follow in the reverse order. *)
Definition client_log (jobs : list h2_job) :=
  flat_map (fun '(i,j) => [D.Opens i; out (h2_head i (h2_fields j) (snd j))]) (numbered 1 jobs) ++
  map out (flat_map (fun '(i,j) => h2_tail i (snd j)) (rev (numbered 1 jobs))).
Theorem client_log_frames jobs :
  flat_map (fun x => match x with D.Frame _ _ _ => [x] | _ => [] end) (client_log jobs) =
  map out (h2_jobs jobs).
Proof.
  unfold client_log,h2_jobs. rewrite flat_map_app,map_app. f_equal.
  - induction (numbered 1 jobs) as [|[i j] l IH]; [reflexivity|]. cbn [map flat_map app]. rewrite IH. reflexivity.
  - induction (flat_map _ (rev _)) as [|f l IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. reflexivity.
Qed.

Definition pick (p : nat * h2_job) := match snd (snd p) with [] => [] | b => [(fst p,b)] end.
Lemma picked i b l : In (i,b) (flat_map pick l) -> b <> [] /\ exists j, In (i,j) l /\ snd j = b.
Proof.
  intros I. apply in_flat_map in I as [[k j] [I K]]. unfold pick in K. cbn [fst snd] in K.
  destruct (snd j) as [|x c] eqn:E; [contradiction|]. destruct K as [K|[]]. injection K as -> <-.
  split; [discriminate|eauto].
Qed.
Lemma picked_once l : NoDup (map fst l) -> NoDup (map fst (flat_map pick l)).
Proof.
  induction l as [|[i j] l IH]; intros N; [constructor|]. inversion N as [|? ? X Y]; subst.
  cbn [flat_map]. unfold pick at 1. cbn [fst snd]. destruct (snd j) as [|x c]; [auto|].
  cbn [app map fst]. constructor; [|auto]. intros I. apply in_map_iff in I as [[k b] [E I]].
  cbn in E. subst k. apply picked in I as [_ (j' & I & _)]. apply X. now apply (in_map fst) in I.
Qed.
Lemma weight_app a b : weight (a ++ b) = (weight a + weight b)%nat.
Proof. unfold weight. now rewrite flat_map_app,length_app. Qed.
Lemma weight_rev l : weight (flat_map pick (rev l)) = weight (flat_map pick l).
Proof.
  induction l as [|p l IH]; [reflexivity|]. cbn [rev flat_map].
  rewrite flat_map_app,!weight_app,IH. cbn [flat_map]. rewrite app_nil_r. lia.
Qed.
Lemma weight_jobs jobs : forall i, weight (flat_map pick (numbered i jobs)) = length (flat_map (@snd _ bytes) jobs).
Proof.
  induction jobs as [|j jobs IH]; intros i; [reflexivity|]. cbn [numbered flat_map].
  rewrite weight_app,IH,length_app. f_equal. unfold pick. cbn [fst snd].
  destruct (snd j); [reflexivity|]. unfold weight. cbn [flat_map snd]. now rewrite app_nil_r.
Qed.
Lemma numbers_from jobs : forall i, NoDup (map fst (numbered i jobs)) /\
  forall k, In k (map fst (numbered i jobs)) -> (i <= k)%nat.
Proof.
  induction jobs as [|j jobs IH]; intros i; cbn [numbered map fst]; [split; [constructor|intros k []]|].
  destruct (IH (i+2)%nat) as [A B]. split.
  - constructor; [|exact A]. intros I. apply B in I. lia.
  - intros k [<-|I]; [lia|]. apply B in I. lia.
Qed.

Lemma close_sound s ws seen due i fs : sound s ws seen due -> ~ In i (map fst due) ->
  exists u, D.one_item s (out (h2_head i fs [])) = D.Fine u /\ sound u ws seen due.
Proof.
  intros J X. destruct J. unfold out,head,h2_head.
  cbn [f_type f_flags f_payload f_sid D.one_item]. change (D.closes _ _) with true. cbv iota.
  cbn [E.sid]. rewrite Nat2Z.id. eexists. split; [reflexivity|].
  constructor; cbn [D.used D.sending D.setting D.window D.mark]; auto.
  - now apply D.without_incl.
  - intros j L. apply filter_In in L as [L _]. auto.
  - intros j c L P. apply keep_other; [eauto|]. intros ->.
    apply X. now apply (in_map fst) in L.
Qed.

Lemma heads_sound due l : NoDup (map fst l) -> ~ In 0%nat (map fst l) ->
  (forall i j, In (i,j) l -> snd j = [] -> ~ In i (map fst due)) ->
  forall s ws seen, sound s ws seen due -> (forall i, In i (map fst l) -> ~ In i seen) ->
  exists u, D.run s (flat_map (fun '(i,j) => [D.Opens i; out (h2_head i (h2_fields j) (snd j))]) l) = D.Fine u /\
    sound u ws (rev (map fst l) ++ seen) due.
Proof.
  induction l as [|[i j] l IH]; intros N Z0 E s ws seen J D0; cbn [flat_map map fst] in *.
  - exists s. split; [reflexivity|exact J].
  - inversion N as [|? ? X Y]; subst.
    destruct (open_sound _ _ _ _ i J ltac:(intros ->; apply Z0; now left) (D0 i (or_introl eq_refl))) as (u & U & K).
    assert (H : exists v, D.one_item u (out (h2_head i (h2_fields j) (snd j))) = D.Fine v /\ sound v ws (i::seen) due).
    { destruct (snd j) as [|x b] eqn:Q.
      - apply close_sound; [exact K|]. eapply E; [now left|exact Q].
      - exists u. split; [apply quiet_out|exact K]. }
    destruct H as (v & V & K').
    destruct (IH Y ltac:(intros I; apply Z0; now right) ltac:(intros k c I; apply (E k c (or_intror I)))
      v ws (i::seen) K') as (w & R & K'').
    + intros k I [<-|S]; [contradiction|]. exact (D0 k (or_intror I) S).
    + exists w. cbn [app D.run]. rewrite U. cbn [D.run]. replace (D.one_item u _) with (D.Fine v) by (symmetry; exact V). split; [exact R|].
      cbn [rev]. now rewrite <- app_assoc.
Qed.
Lemma tails_sound ws seen due : (forall i b, In (i,b) due -> In i seen /\ i <> 0%nat /\ b <> []) ->
  forall s, sound s ws seen due ->
  exists u, D.run s (map out (flat_map (fun p => h2_tail (fst p) (snd p)) due)) = D.Fine u.
Proof.
  induction due as [|[i b] due IH]; intros A s J; [exists s; reflexivity|].
  destruct (A i b (or_introl eq_refl)) as (I & Z0 & N).
  destruct (tail_sound _ _ _ _ _ _ J I Z0 N) as (u & U & K).
  destruct (IH ltac:(intros k c L; apply (A k c (or_intror L))) u K) as (v & V).
  exists v. cbn [flat_map fst snd]. destruct b as [|x b]; [contradiction|].
  cbn [h2_tail app map D.run]. now rewrite U.
Qed.

Theorem client_complies jobs x : h2_open jobs = Some x ->
  x = H2Send.emit_preface RClient [] ++ flat_map h2_wire (h2_jobs jobs) /\
  forall t, Forall calm t -> D.sender_complies D.fresh (client_log jobs ++ t).
Proof.
  intros O. destruct (open_checked _ _ O) as (_ & _ & w & X & _ & S & W0). subst w.
  split; [exact X|]. intros t T. split; [exact fresh_sane|].
  unfold h2_open in O. destruct (_ && _) eqn:B; [|discriminate]. clear O X.
  rewrite !andb_true_iff in B. destruct B as [[_ L] _]. apply Nat.leb_le in L.
  destruct (scan_clean _ _ _ S) as [C _]. destruct (numbers_from jobs 1) as [N M].
  set (js := numbered 1 jobs) in *. set (due := flat_map pick (rev js)).
  assert (NR : NoDup (map fst (rev js))) by (rewrite map_rev; now apply NoDup_rev).
  assert (J : sound D.fresh send0 [] due).
  { apply sound_fresh.
    - unfold due. rewrite weight_rev. unfold js. now rewrite weight_jobs.
    - now apply picked_once.
    - apply Forall_forall. intros [i b] I. cbn [snd]. unfold due in I.
      apply picked in I as [Q (j & I & <-)]. rewrite Forall_forall in C.
      destruct (snd j) as [|y c] eqn:E; [contradiction|].
      specialize (C (mkFrame FT_DATA FL_END_STREAM i (y::c))).
      apply Nat.ltb_ge. apply (checked_size (mkFrame FT_DATA FL_END_STREAM i (y::c))), C.
      unfold h2_jobs. apply in_or_app. right. fold js. apply in_flat_map. exists (i,j).
      split; [exact I|]. rewrite E. now left. }
  destruct (heads_sound due js N) with (s := D.fresh) (ws := send0) (seen := @nil nat) as (u & U & K); auto.
  { intros I. apply M in I. lia. }
  { intros i j I E K. apply in_map_iff in K as [[k b] [Q K]]. cbn in Q. subst k.
    apply picked in K as [Z0 (j' & K & E')]. apply in_rev in K.
    enough (j = j') by (subst j'; apply Z0; rewrite <- E'; exact E). clear -N I K. induction js as [|[k h] l IH]; [contradiction|].
    inversion N as [|? ? X Y]; subst. destruct I as [I|I],K as [K|K]; try congruence; auto.
    - injection I as -> ->. exfalso. apply X. now apply (in_map fst) in K.
    - injection K as -> ->. exfalso. apply X. now apply (in_map fst) in I. }
  destruct (tails_sound send0 (rev (map fst js) ++ []) due) with (s := u) as (v & V); [|exact K|].
  { intros i b I. unfold due in I. apply picked in I as [Q (j & I & _)]. apply in_rev in I.
    apply (in_map fst) in I. cbn [fst] in I. split; [apply in_or_app; left; now apply in_rev in I|].
    split; [apply M in I; lia|exact Q]. }
  assert (V' : D.run u (map out (flat_map (fun '(i,j) => h2_tail i (snd j)) (rev js))) = D.Fine v).
  { rewrite <- V. do 2 f_equal. unfold due. clear. induction (rev js) as [|[i j] l IH]; [reflexivity|].
    cbn [flat_map]. rewrite flat_map_app. f_equal; [|exact IH]. unfold pick. cbn [fst snd].
    destruct (snd j); [reflexivity|]. cbn [flat_map fst snd]. now rewrite app_nil_r. }
  unfold client_log. fold js. rewrite <- app_assoc.
  eapply fine_app; [exact U|]. eapply fine_app; [exact V'|]. now apply blameless.
Qed.
