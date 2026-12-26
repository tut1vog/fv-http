(** RFC 9204. Sending decoder feedback, applying it to the opposite
    direction, and classifying failures at protocol boundaries. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackTable HFQpackSection
  HFQpackState HFQpackDecode HFQpackWire HFQpackBridge HFQpackInput.
From FvHttp Require HFH3Control HFH3ControlSettings.
Import ListNotations.
Module H := HFH3Control.
Module S3 := HFH3ControlSettings.

(** High bits and payload bits share one octet. Check all possible
    payloads once, independently of the size of the encoded integer. *)
Definition put (n : N) :=
  match Byte.of_nat (N.to_nat n) with Some b => b | None => x00 end.
Lemma finite_check (f : N -> bool) k :
  forallb (fun i => f (N.of_nat i)) (seq 0 k) = true ->
  forall n, (n < N.of_nat k)%N -> f n = true.
Proof.
  rewrite forallb_forall. intros A n L.
  assert (I : In (N.to_nat n) (seq 0 k)) by (apply in_seq; lia).
  specialize (A (N.to_nat n) I).
  now rewrite N2Nat.id in A.
Qed.

Local Open Scope N_scope.
Lemma digit n : n < 128 ->
  flag (put n) 7 = false /\ octet (put n) mod 128 = n /\
  flag (put (128+n)) 7 = true /\ octet (put (128+n)) mod 128 = n.
Proof.
  pose proof (finite_check (fun i =>
    negb (flag (put i) 7) && (octet (put i) mod 128 =? i) &&
    flag (put (128+i)) 7 && (octet (put (128+i)) mod 128 =? i))
    128%nat ltac:(vm_compute; reflexivity) n) as D.
  intros L. specialize (D L). repeat rewrite andb_true_iff in D.
  rewrite negb_true_iff, !N.eqb_eq in D. tauto.
Qed.

Fixpoint digits (fuel : nat) (n : N) : bytes :=
  match fuel with
  | O => []
  | S k => if n <? 128 then [put n]
           else put (128 + n mod 128) :: digits k (n / 128)
  end.
Lemma digits_read fuel n a w tail :
  n < N.of_nat fuel ->
  rest_integer (digits fuel n ++ tail) a w = Some (a + w*n,tail).
Proof.
  revert n a w. induction fuel as [|k IH]; intros n a w L; [lia|].
  cbn [digits]. destruct (n <? 128) eqn:E; cbn [app rest_integer].
  - apply N.ltb_lt in E. destruct (digit n E) as [F [M _]]. now rewrite F,M.
  - apply N.ltb_ge in E.
    destruct (digit (n mod 128) (N.mod_lt n 128 ltac:(lia))) as [_ [_ [F M]]].
    pose proof (N.div_mod n 128 ltac:(lia)) as D.
    pose proof (N.div_lt n 128 ltac:(lia) ltac:(lia)).
    rewrite F,M,IH by lia. f_equal. f_equal. nia.
Qed.

Definition suffix n mask :=
  if n <? mask then [] else digits (S (N.to_nat (n-mask))) (n-mask).
Definition prefixed tag width n :=
  let mask := N.pred (2 ^ N.of_nat width) in
  put (tag + N.min n mask) :: suffix n mask.
Lemma prefixed_read tag width n tail :
  (1 <= width <= 8)%nat ->
  (forall i, i < 2 ^ N.of_nat width ->
     octet (put (tag+i)) mod (2 ^ N.of_nat width) = i) ->
  raw_integer width (prefixed tag width n ++ tail) = Some (n,tail).
Proof.
  intros [A B] M. apply Nat.leb_le in A. apply Nat.leb_le in B.
  unfold prefixed. cbn [raw_integer app]. rewrite A,B. cbn [andb].
  assert (0 < 2 ^ N.of_nat width) by (apply N.neq_0_lt_0, N.pow_nonzero; lia).
  rewrite M by lia. unfold suffix. destruct (n <? _) eqn:E.
  - apply N.ltb_lt in E. rewrite N.min_l by lia.
    destruct (N.eqb n _) eqn:Q; [apply N.eqb_eq in Q; lia|reflexivity].
  - apply N.ltb_ge in E. rewrite N.min_r by lia.
    rewrite N.eqb_refl, digits_read by lia. f_equal. f_equal. lia.
Qed.

Definition write_feedback f :=
  match f with
  | Ack id => prefixed 128 7 (N.of_nat id)
  | Cancel id => prefixed 64 6 (N.of_nat id)
  | Increment n => prefixed 0 6 (N.of_nat n)
  end.

Lemma narrow tag : tag = 0 \/ tag = 64 ->
  forall i, i < 64 ->
  flag (put (tag+i)) 7 = false /\ flag (put (tag+i)) 6 = (tag =? 64) /\
  octet (put (tag+i)) mod 64 = i.
Proof.
  intros T i L.
  assert (C : forallb (fun j => let x := N.of_nat j in
    negb (flag (put (tag+x)) 7) && Bool.eqb (flag (put (tag+x)) 6) (tag =? 64) &&
    (octet (put (tag+x)) mod 64 =? x)) (seq 0 64) = true).
  { destruct T as [-> | ->]; vm_compute; reflexivity. }
  pose proof (finite_check (fun x =>
    negb (flag (put (tag+x)) 7) && Bool.eqb (flag (put (tag+x)) 6) (tag =? 64) &&
    (octet (put (tag+x)) mod 64 =? x)) 64%nat C i L) as D.
  rewrite !andb_true_iff, negb_true_iff, Bool.eqb_true_iff, N.eqb_eq in D. tauto.
Qed.
Local Close Scope N_scope.

Lemma prefixed_number tag width n tail :
  1 <= width <= 8 ->
  (forall i, (i < 2 ^ N.of_nat width)%N ->
     (octet (put (tag+i)) mod (2 ^ N.of_nat width))%N = i) ->
  number unlimited width (prefixed tag width (N.of_nat n) ++ tail) = Some (n,tail).
Proof.
  intros W M. unfold number, integer. rewrite prefixed_read by assumption.
  cbn [within unlimited value_limit byte_limit andb option_map fst snd].
  now rewrite Nat2N.id.
Qed.

Theorem feedback_roundtrip f tail :
  read_feedback unlimited (write_feedback f ++ tail) = Some (f,tail).
Proof.
  destruct f as [id|id|id]; cbn [write_feedback].
  - pose proof (prefixed_number 128%N 7 id tail ltac:(lia)
      (fun i L => proj2 (proj2 (proj2 (digit i L))))) as R.
    change (number unlimited 7 ((put (128 + N.min (N.of_nat id) 127)) :: suffix (N.of_nat id) 127 ++ tail) = Some (id,tail)) in R.
    change (read_feedback unlimited ((put (128 + N.min (N.of_nat id) 127)) :: suffix (N.of_nat id) 127 ++ tail) = Some (Ack id,tail)).
    destruct (digit (N.min (N.of_nat id) 127) ltac:(lia)) as [_ [_ [F _]]].
    cbn [read_feedback]. rewrite F. rewrite R. reflexivity.
  - pose proof (prefixed_number 64%N 6 id tail ltac:(lia)
      (fun i L => proj2 (proj2 (narrow 64%N (or_intror eq_refl) i L)))) as R.
    change (number unlimited 6 ((put (64 + N.min (N.of_nat id) 63)) :: suffix (N.of_nat id) 63 ++ tail) = Some (id,tail)) in R.
    change (read_feedback unlimited ((put (64 + N.min (N.of_nat id) 63)) :: suffix (N.of_nat id) 63 ++ tail) = Some (Cancel id,tail)).
    destruct (narrow 64%N (or_intror eq_refl) (N.min (N.of_nat id) 63) ltac:(lia))
      as [F [G _]].
    cbn [read_feedback]. rewrite F,G. rewrite R. reflexivity.
  - pose proof (prefixed_number 0%N 6 id tail ltac:(lia)
      (fun i L => proj2 (proj2 (narrow 0%N (or_introl eq_refl) i L)))) as R.
    change (number unlimited 6 ((put (0 + N.min (N.of_nat id) 63)) :: suffix (N.of_nat id) 63 ++ tail) = Some (id,tail)) in R.
    change (read_feedback unlimited ((put (0 + N.min (N.of_nat id) 63)) :: suffix (N.of_nat id) 63 ++ tail) = Some (Increment id,tail)).
    destruct (narrow 0%N (or_introl eq_refl) (N.min (N.of_nat id) 63) ltac:(lia))
      as [F [G _]].
    cbn [read_feedback]. rewrite F,G. rewrite R. reflexivity.
Qed.

Definition send_section_ack s := option_map write_feedback (acknowledge s).
Theorem ack_generated d s fs f d' tail :
  decoder_step d (Deliver s fs f) d' -> ric s <> 0 ->
  f = Some (Ack (stream s)) /\
  exists wire, send_section_ack s = Some wire /\
    read_feedback unlimited (wire ++ tail) = Some (Ack (stream s),tail).
Proof.
  intros D R. split; [eapply report_nonzero; eauto|].
  unfold send_section_ack, acknowledge. apply Nat.eqb_neq in R. rewrite R.
  eexists. split; [reflexivity|apply feedback_roundtrip].
Qed.

Inductive stop := Abandoned | Reset (ended processed : bool).
Definition needs_cancel why :=
  match why with Abandoned => true | Reset e p => negb (e && p) end.
Definition drop_stream d id :=
  Decoder (resident_table d) (reported d) (remove_stream id (pending d)) (allowance d).
Definition stop_read d id why omit :=
  if needs_cancel why then
    let f := if omit && (maximum (resident_table d) =? 0)
             then None else Some (Cancel id) in
    (drop_stream d id, option_map write_feedback f)
  else (d,None).

Theorem reset_cancel d id why omit tail :
  (why = Abandoned \/ (exists e p, why = Reset e p /\ (e = false \/ p = false))) ->
  exists f, decoder_step d (Abandon id f) (drop_stream d id) /\
    stop_read d id why omit = (drop_stream d id,option_map write_feedback f) /\
    ((maximum (resident_table d) = 0 /\ f = None) \/
     (f = Some (Cancel id) /\
      read_feedback unlimited (write_feedback (Cancel id) ++ tail) = Some (Cancel id,tail))).
Proof.
  intros W. assert (N : needs_cancel why = true).
  { destruct W as [-> | [e [p [-> E]]]]; [reflexivity|].
    destruct e,p; intuition discriminate. }
  unfold stop_read. rewrite N. destruct (omit && _) eqn:O.
  - apply andb_true_iff in O as [_ L]. apply Nat.eqb_eq in L.
    exists None. split; [constructor; right; auto|auto].
  - exists (Some (Cancel id)). split; [constructor; left; reflexivity|].
    split; [reflexivity|right; split; [reflexivity|apply feedback_roundtrip]].
Qed.

Theorem cancellation_received e id tail :
  decoder_input unlimited e (write_feedback (Cancel id) ++ tail) =
  Some (Encoder (dynamic e) (known e) (remove_stream id (outstanding e)) (budget e),tail).
Proof. unfold decoder_input. rewrite feedback_roundtrip. reflexivity. Qed.

Definition catch_up d := actual d - reported d.
Theorem increment_generated d tail :
  reported d < actual d ->
  decoder_step d (Notify (catch_up d))
    (Decoder (resident_table d) (actual d) (pending d) (allowance d)) /\
  read_feedback unlimited (write_feedback (Increment (catch_up d)) ++ tail) =
    Some (Increment (catch_up d),tail).
Proof.
  intros L. split; [|apply feedback_roundtrip].
  replace (actual d) with (reported d + catch_up d) by (unfold catch_up; lia).
  apply notify; unfold catch_up; lia.
Qed.

(** §3.2.3. Rejected early data uses the ordinary client startup view. *)
Inductive startup := Server | Ordinary | Rejected | Early (old : option S3.parameters).
Definition mode who :=
  match who with Early old => S3.ZeroRTT old | _ => S3.OneRTT end.
Definition before_settings who :=
  from_peer (S3.initial (mode who) S3.default_value).
Theorem ordinary_zero who :
  who = Server \/ who = Ordinary \/ who = Rejected ->
  before_settings who = fresh 0 0 /\
  forall cmd e', ~ update (before_settings who) cmd e'.
Proof.
  intros [-> | [-> | ->]]; split; try reflexivity;
    apply zero_no_instructions; reflexivity.
Qed.
Theorem remembered_capacity old :
  maximum (dynamic (before_settings (Early old))) =
    match old with None => 0 | Some v => match v 1 with None => 0 | Some n => n end end.
Proof. destruct old; reflexivity. Qed.
Definition server_setting old (new : option nat) := old <> 0 -> new = Some old.
Definition connection_error (err : option fault) :=
  option_map (fun e => (Connection,e)) err.
Theorem resumed_setting old new :
  (server_setting old new <-> early_capacity old new = None) /\
  (~ server_setting old new ->
    connection_error (early_capacity old new) = Some (Connection,DecoderStreamError)).
Proof.
  unfold server_setting, early_capacity. destruct (old =? 0) eqn:E.
  - apply Nat.eqb_eq in E. intuition congruence.
  - apply Nat.eqb_neq in E. destruct new as [n|]; [|intuition congruence].
    destruct (old =? n) eqn:N.
    + apply Nat.eqb_eq in N. intuition congruence.
    + apply Nat.eqb_neq in N. intuition congruence.
Qed.

(** Single-octet tags, including the extended-integer case. *)
Theorem capacity_tag p b xs n rest :
  flag b 7 = false -> flag b 6 = false -> flag b 5 = true ->
  number p 5 (b::xs) = Some (n,rest) ->
  read_instruction p (b::xs) = Some (SetCapacity n,rest).
Proof. intros A B C D. cbn [read_instruction]. now rewrite A,B,C,D. Qed.
Theorem duplicate_tag p b xs n rest :
  flag b 7 = false -> flag b 6 = false -> flag b 5 = false ->
  number p 5 (b::xs) = Some (n,rest) ->
  read_instruction p (b::xs) = Some (Duplicate n,rest).
Proof. intros A B C D. cbn [read_instruction]. now rewrite A,B,C,D. Qed.
Theorem capacity_no_ack d n :
  n <= maximum (resident_table d) ->
  let d' := Decoder (resize (resident_table d) n) (reported d) (pending d) (allowance d) in
  decoder_step d (Instruction (SetCapacity n)) d' /\
  actual d' = actual d /\ reported d' = reported d.
Proof.
  intros L d'. split.
  - constructor. cbn [apply_instruction]. now rewrite (proj2 (Nat.leb_le _ _) L).
  - split; [apply shrink_count|reflexivity].
Qed.

(** Semantic errors in a field section are connection errors. Waiting
    is not failure. Implementation limits are handled separately below. *)
Definition section_error outcome :=
  match outcome with
  | Failed => Some (Connection,DecompressionFailed)
  | Wait | Decoded _ => None
  end.
Theorem blocked_error d s :
  allowance d < blocked_count (actual d) (pending d ++ [s]) ->
  connection_error (arrival_error d s) = Some (Connection,DecompressionFailed).
Proof. intros L. now rewrite (excess_blocked d s L). Qed.
Theorem low_count t policy s :
  ric s <= inserted t -> ric s < needed s ->
  section_error (decode_section t policy s) = Some (Connection,DecompressionFailed).
Proof. intros A B. now rewrite (below_minimum t policy s A B). Qed.
Theorem high_count t s fs :
  ric s <= inserted t -> needed s < ric s ->
  expand t (base s) (lines s) = Some fs ->
  section_error (decode_section t true s) = Some (Connection,DecompressionFailed) /\
  decode_section t false s = Decoded fs.
Proof. intros A B C. destruct (higher_choice t s fs A B C) as [-> D]. auto. Qed.
Theorem bad_reference t policy s i :
  ric s <= inserted t -> In i (refs s) -> i < dropped t \/ ric s <= i ->
  section_error (decode_section t policy s) = Some (Connection,DecompressionFailed).
Proof.
  intros A B [L|L].
  - unfold decode_section. rewrite (proj2 (Nat.ltb_ge _ _) A).
    rewrite (evicted_failure _ _ _ _ B L). destruct (_ || _); reflexivity.
  - now rewrite (out_of_declaration t policy s i A B L).
Qed.
Theorem bad_prefix t id code sign delta ls policy :
  reconstruct (maximum t) (inserted t) code = None ->
  section_error (from_prefix t id code sign delta ls policy) =
    Some (Connection,DecompressionFailed).
Proof. intros E. unfold from_prefix. now rewrite E. Qed.
Theorem bad_static i :
  99 <= i ->
  connection_error (static_error false i) = Some (Connection,DecompressionFailed) /\
  connection_error (static_error true i) = Some (Connection,EncoderStreamError).
Proof. intros L. destruct (static_failure i L) as [A B]. now rewrite A,B. Qed.
Theorem evicted_instruction t i a :
  relative (inserted t) i = Some a -> a < dropped t ->
  connection_error (instruction_error t (Duplicate i)) = Some (Connection,EncoderStreamError) /\
  forall v, connection_error (instruction_error t (WithName false i v)) =
    Some (Connection,EncoderStreamError).
Proof.
  intros A L. destruct (evicted_ref t i a A L) as [D W].
  rewrite D. split; [reflexivity|intros v; now rewrite W].
Qed.
Theorem excessive_capacity t n :
  maximum t < n ->
  connection_error (instruction_error t (SetCapacity n)) = Some (Connection,EncoderStreamError).
Proof. intros L. now rewrite (increase_over_limit t n L). Qed.
Theorem insert_resolved t cmd f :
  resolve t cmd = Some f ->
  (cost f <= capacity t -> apply_instruction t cmd = Some (append t f)) /\
  (capacity t < cost f ->
    connection_error (instruction_error t cmd) = Some (Connection,EncoderStreamError)).
Proof.
  intros R. unfold instruction_error,apply_instruction.
  destruct cmd; [discriminate| | | ]; rewrite R; split; intros L.
  all: first [rewrite (proj2 (Nat.leb_le _ _) L) | rewrite (proj2 (Nat.leb_gt _ _) L)];
    reflexivity.
Qed.
Theorem no_pending_ack e id :
  (forall s, In s (outstanding e) -> stream s <> id) ->
  connection_error (feedback_error e (Ack id)) = Some (Connection,DecoderStreamError).
Proof. intros A. now rewrite (spurious_ack e id A). Qed.
Theorem invalid_increase e n :
  n = 0 \/ inserted (dynamic e) < known e + n ->
  connection_error (feedback_error e (Increment n)) = Some (Connection,DecoderStreamError).
Proof. intros A. now rewrite (invalid_increment e n A). Qed.

Definition refused out :=
  match out with
  | H.Refused cause => Some (Connection,cause)
  | H.Added _ => None
  end.
Theorem duplicate_stream who seen id k out :
  k = H.Encoder \/ k = H.Decoder -> H.occupied k seen ->
  H.register who seen id k out -> refused out = Some (Connection,H.StreamCreation).
Proof.
  intros K O R. assert (C : H.critical k = true) by (destruct K as [-> | ->]; reflexivity).
  now rewrite (H.registering_critical who seen id k out C O R).
Qed.
Theorem closed_stream k :
  k = H.Encoder \/ k = H.Decoder ->
  option_map (fun e => (Connection,e)) (H.ended_stream (Some k)) =
    Some (Connection,H.ClosedCritical).
Proof. intros [-> | ->]; reflexivity. Qed.

Definition numeric_error loc p w x :=
  match raw_integer w x with
  | Some (n,r) => if within p n (length x - length r) then None else Some (oversize loc)
  | None => None
  end.
Theorem numeric_overflow loc p w x n r :
  raw_integer w x = Some (n,r) -> within p n (length x - length r) = false ->
  integer p w x = None /\ numeric_error loc p w x = Some (oversize loc).
Proof.
  intros R L. split; [eapply excess; eauto|].
  unfold numeric_error. now rewrite R,L.
Qed.
Theorem range_62 p w x n r :
  supporting_range p -> raw_integer w x = Some (n,r) ->
  (n <= 2^62-1)%N -> length x - length r <= 10 ->
  integer p w x = Some (n,r).
Proof.
  destruct p as [[v|] [k|]]; intros [V K] R L B;
    cbn [integer_range value_limit byte_limit] in V,K;
    unfold integer; rewrite R; unfold within; cbn [value_limit byte_limit];
    try rewrite (proj2 (N.leb_le n v) ltac:(lia));
    try rewrite (proj2 (Nat.leb_le (length x - length r) k) ltac:(lia)); reflexivity.
Qed.

(** Sender-side registration. Each endpoint has its own outgoing log. *)
Inductive opened : H.registry -> Prop :=
| no_streams : opened []
| open_next seen id k :
    opened seen -> (k = H.Encoder \/ k = H.Decoder) ->
    ~ H.occupied k seen -> opened ((id,k)::seen).
Definition incoming_eq (a b : H.incoming) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Theorem one_outgoing seen k :
  opened seen -> count_occ incoming_eq (map snd seen) k <= 1.
Proof.
  intros O. induction O as [|seen id t O IH T N]; [simpl; lia|].
  cbn [map snd count_occ]. destruct (incoming_eq t k) as [-> | _]; [|exact IH].
  unfold H.occupied in N. rewrite (proj1 (count_occ_not_In incoming_eq _ _) N). lia.
Qed.

Definition sign_delta count base :=
  if base <? count then (true,count - S base) else (false,base-count).
Theorem sent_base count base :
  let '(sign,delta) := sign_delta count base in
  section_base count sign delta = Some base.
Proof.
  unfold sign_delta. destruct (base <? count) eqn:E; cbn [section_base].
  - apply Nat.ltb_lt in E. rewrite (proj2 (Nat.ltb_lt (count - S base) count) ltac:(lia)).
    f_equal. lia.
  - apply Nat.ltb_ge in E. f_equal. lia.
Qed.

From FvHttp Require HFOrigin HFH3TransitionPolicy.
Module P := HFH3TransitionPolicy.
Definition origin_access (owner : nat -> HFOrigin.origin) public u s :=
  match HFOrigin.origin_of u with
  | Some actor => P.isolated owner public actor s
  | None => forall i, In i (refs s) -> public i
  end.
Theorem origin_isolation owner public u v s t :
  HFOrigin.origin_of u <> HFOrigin.origin_of v ->
  origin_access owner public u s -> origin_access owner public v t ->
  forall i, In i (refs s) -> In i (refs t) -> public i.
Proof.
  unfold origin_access. destruct (HFOrigin.origin_of u), (HFOrigin.origin_of v);
    intros N A B i I J; specialize (A i I); specialize (B i J); intuition congruence.
Qed.

Definition variants (past : list field) name :=
  nodup (list_eq_dec Byte.byte_eq_dec)
    (map snd (filter (fun f => bytes_eqb (fst f) name) past)).
Definition choose_line limit past (f : field) (normal : field -> line) :=
  if limit <=? length (variants past (fst f)) then Literal true f else normal f.
Theorem penalize_variants limit past f normal t b :
  limit <= length (variants past (fst f)) ->
  let l := choose_line limit past f normal in
  referral b l = None /\ never_index l = true /\ materialize t b l = Some f.
Proof.
  intros L. unfold choose_line. rewrite (proj2 (Nat.leb_le _ _) L). auto.
Qed.

(** Specialize the wire dispatch to the field and insertion tags.
    The string widths below exclude the Huffman bit. *)
Theorem insert_name_tag p b xs i mid v rest :
  flag b 7 = true -> number p 6 (b::xs) = Some (i,mid) ->
  literal p 7 mid = Some (v,rest) ->
  read_instruction p (b::xs) = Some (WithName (flag b 6) i v,rest).
Proof. intros H I V. cbn [read_instruction]. now rewrite H,I,V. Qed.
Theorem indexed_tag p b xs i rest :
  flag b 7 = true -> number p 6 (b::xs) = Some (i,rest) ->
  read_line p (b::xs) =
    Some (Indexed (if flag b 6 then Static i else Before i),rest).
Proof. intros H I. cbn [read_line]. rewrite H. unfold index_line. now rewrite I. Qed.
Theorem named_tag p b xs i mid v rest :
  flag b 7 = false -> flag b 6 = true -> number p 4 (b::xs) = Some (i,mid) ->
  literal p 7 mid = Some (v,rest) ->
  read_line p (b::xs) =
    Some (Named (flag b 5) (if flag b 4 then Static i else Before i) v,rest).
Proof.
  intros A B I V. cbn [read_line]. rewrite A,B. unfold name_line.
  rewrite I,V. destruct (flag b 4); reflexivity.
Qed.
Theorem post_name_tag p b xs i mid v rest :
  flag b 7 = false -> flag b 6 = false -> flag b 5 = false -> flag b 4 = false ->
  number p 3 (b::xs) = Some (i,mid) -> literal p 7 mid = Some (v,rest) ->
  read_line p (b::xs) = Some (Named (flag b 3) (After i) v,rest).
Proof.
  intros A B C D I V. cbn [read_line]. rewrite A,B,C,D.
  unfold name_line. now rewrite I,V.
Qed.
Theorem literal_tag p b xs name mid v rest :
  flag b 7 = false -> flag b 6 = false -> flag b 5 = true ->
  literal p 3 (b::xs) = Some (name,mid) -> literal p 7 mid = Some (v,rest) ->
  read_line p (b::xs) = Some (Literal (flag b 4) (name,v),rest).
Proof.
  intros A B C I V. cbn [read_line]. rewrite A,B,C.
  unfold literal_line. now rewrite I,V.
Qed.

Theorem first_capacity cap cmd t :
  apply_instruction (start cap) cmd = Some t ->
  exists n, cmd = SetCapacity n /\ n <= cap /\ capacity t = n /\ entries t = [].
Proof.
  destruct cmd as [n|[name v]|s i v|i]; cbn [apply_instruction].
  - cbn [start maximum].
    destruct (n <=? cap) eqn:E; [|discriminate]. apply Nat.leb_le in E.
    intros Q. injection Q as <-. exists n. auto.
  - discriminate.
  - destruct (resolve _ _); [|discriminate]. discriminate.
  - discriminate.
Qed.
Theorem source_table t b i :
  fetch t b (Static i) = QpackStatic.rfc_sget i /\
  fetch t b (Before i) =
    match relative b i with Some a => lookup t a | None => None end /\
  fetch t b (After i) = lookup t (b+i).
Proof. auto. Qed.
