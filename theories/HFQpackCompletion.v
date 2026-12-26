(** RFC 9204. Compositions over the existing wire and table operations. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec QpackStatic HFHpackWire HFQpackTable HFQpackSection
  HFQpackState HFQpackDecode HFQpackWire HFQpackBridge HFQpackInput HFQpackAudit.
From FvHttp Require HFH3Control HFH3TransitionPolicy HFH3ControlWire.
Import ListNotations.
Module P := HFH3TransitionPolicy.

(** The draining boundary is selected by the encoder. Copy first,
    then refer above the boundary, even if the source was evicted. *)
Theorem fresh_copy t i a f drain :
  relative (inserted t) i = Some a -> lookup t a = Some f ->
  a < drain <= inserted t -> cost f <= capacity t ->
  let l := Indexed (After 0) in
  apply_instruction t (Duplicate i) = Some (append t f) /\
  referral (inserted t) l = Some (inserted t) /\
  drain <= inserted t < inserted (append t f) /\
  materialize (append t f) (inserted t) l = Some f.
Proof.
  intros R L D C. split.
  - apply duplicate_permitted; [unfold encoder_ref; now rewrite R|assumption].
  - cbn [referral dynamic_index materialize fetch].
    rewrite Nat.add_0_r,append_count,new_index. intuition lia.
Qed.

Definition fifo t cmd u :=
  exists n, n <= length (entries t) /\ dropped u = dropped t + n /\
    entries u = skipn n (entries t) ++
      match resolve t cmd with None => [] | Some f => [f] end.
Theorem fifo_update t cmd u :
  apply_instruction t cmd = Some u -> fifo t cmd u.
Proof.
  unfold fifo,apply_instruction. destruct cmd as [k|f|s i v|i].
  { destruct (_ <=? _); [|discriminate]. intros [= <-].
    exists (discard_count k (entries t)). split; [apply minimal_discard|].
    cbn [resolve]. rewrite app_nil_r. split; reflexivity. }
  all: destruct (resolve t _) as [row|]; [|discriminate];
    destruct (_ <=? _); [|discriminate]; intros [= <-];
    exists (discard_count (capacity t - cost row) (entries t));
    split; [apply minimal_discard|split; reflexivity].
Qed.
Theorem initial_fifo max name : cost (name,[]) <= max ->
  entries (start max) = [] /\
  let t := resize (start max) max in
  apply_instruction (start max) (SetCapacity max) = Some t /\
  apply_instruction t (Insert (name,[])) = Some (append t (name,[])) /\
  entries (append t (name,[])) = [(name,[])].
Proof.
  intros C. split; [reflexivity|]. split.
  - cbn [apply_instruction start maximum]. now rewrite Nat.leb_refl.
  - split; [apply (proj1 (insert_resolved (resize (start max) max) (Insert (name,[])) (name,[]) eq_refl)); exact C|reflexivity].
Qed.

Definition choose_private (sensitive low_entropy : bool) (normal : field -> line) f :=
  if sensitive || low_entropy then Literal true f else normal f.
Theorem private_field s low normal f t b :
  s = true \/ low = true ->
  let l := choose_private s low normal f in
  never_index l = true /\ referral b l = None /\ materialize t b l = Some f /\
  forall r, ~ protect l (QPACK (Indexed r)).
Proof.
  intros C. apply orb_true_iff in C. unfold choose_private. rewrite C.
  repeat split. intros r. apply no_reindex. reflexivity.
Qed.

(** Nine base-128 digits suffice after the shared first octet. *)
Lemma digits_bound k fuel n :
  (n < 128 ^ N.of_nat (S k))%N -> length (digits fuel n) <= S k.
Proof.
  revert fuel n. induction k as [|k IH]; intros [|fuel] n L; cbn [digits length]; try lia.
  - change (n < 128)%N in L. rewrite (proj2 (N.ltb_lt _ _) L). reflexivity.
  - destruct (n <? 128)%N; cbn [length]; [lia|].
    apply le_n_S, IH. rewrite Nat2N.inj_succ, N.pow_succ_r in L by lia.
    apply N.Div0.div_lt_upper_bound; lia.
Qed.
Lemma compact_bound tag width n :
  (n <= 2^62-1)%N -> length (prefixed tag width n) <= 10.
Proof.
  intros V. unfold prefixed,suffix. cbn [length].
  destruct (n <? _)%N; [cbn; lia|].
  apply le_n_S, (digits_bound 8). rewrite (eq_refl : (128 ^ N.of_nat 9 = 9223372036854775808)%N). lia.
Qed.
Lemma tag_payload tag width :
  let period := (2 ^ N.of_nat width)%N in
  (tag mod period = 0)%N -> (tag + period <= 256)%N ->
  forall i, (i < period)%N -> (octet (put (tag+i)) mod period)%N = i.
Proof.
  intros p M B i L.
  assert (A : octet (put (tag+i)) = (tag+i)%N).
  { apply N.eqb_eq. apply (finite_check (fun j => (octet (put j) =? j)%N) 256
      ltac:(vm_compute; reflexivity)). change ((tag + i) < 256)%N. lia. }
  rewrite A,N.Div0.add_mod,M,N.add_0_l,(N.mod_small _ _ L).
  apply N.mod_small. exact L.
Qed.
Theorem canonical_range p tag width n tail :
  supporting_range p -> 1 <= width <= 8 ->
  (tag mod (2 ^ N.of_nat width) = 0)%N -> (tag + 2 ^ N.of_nat width <= 256)%N ->
  (n <= 2^62-1)%N ->
  integer p width (prefixed tag width n ++ tail) = Some (n,tail).
Proof.
  intros S W M B V. apply range_62; try assumption.
  - apply prefixed_read; [assumption|apply tag_payload; assumption].
  - rewrite length_app. pose proof (compact_bound tag width n V). lia.
Qed.

Theorem arbitrary_representation loc p w x n r :
  supporting_range p -> raw_integer w x = Some (n,r) -> (n <= 2^62-1)%N ->
  match byte_limit p with
  | Some k => if length x - length r <=? k then integer p w x = Some (n,r)
              else integer p w x = None /\ numeric_error loc p w x = Some (oversize loc)
  | None => integer p w x = Some (n,r)
  end.
Proof.
  intros [S _] R V. unfold integer, numeric_error,within. rewrite R.
  unfold integer_range in S. destruct (value_limit p) as [v|];
    try rewrite (proj2 (N.leb_le n v) ltac:(lia));
    destruct (byte_limit p) as [k|]; try reflexivity;
    destruct (_ <=? k); auto.
Qed.

(** The encoded and expanded lengths are independent of both integer
    limits. A None from the underlying parser is not a length diagnosis. *)
Inductive checked_string :=
| Undecided
| Exceeded (reason : scope * fault)
| Content (data rest : bytes).
Definition checked_literal loc p encoded expanded w x :=
  match raw_integer w x with
  | None => Undecided
  | Some (n,r) =>
    if within p n (length x - length r) && (n <=? N.of_nat encoded)%N then
      match literal p w x with
      | None => Undecided
      | Some (data,rest) =>
        if length data <=? expanded then Content data rest else Exceeded (oversize loc)
      end
    else Exceeded (oversize loc)
  end.
Theorem literal_limits loc p a b w x data rest :
  checked_literal loc p a b w x = Content data rest <->
  exists n r, raw_integer w x = Some (n,r) /\
    within p n (length x - length r) = true /\
    (n <= N.of_nat a)%N /\ length data <= b /\ literal p w x = Some (data,rest).
Proof.
  unfold checked_literal. split.
  - destruct (raw_integer w x) as [[n r]|] eqn:E; [|discriminate].
    destruct (_ && _)%bool eqn:C; [|discriminate].
    rewrite andb_true_iff,N.leb_le in C.
    destruct (literal p w x) as [[d t]|] eqn:L; [|discriminate].
    destruct (_ <=? _) eqn:B; [|discriminate].
    apply Nat.leb_le in B. intros [= <- <-]. exists n,r. intuition.
  - intros (n&r&R&C&A&B&L).
    rewrite R,C,L,(proj2 (N.leb_le _ _) A),(proj2 (Nat.leb_le _ _) B). reflexivity.
Qed.
Theorem limit_failure loc p a b w x n r :
  raw_integer w x = Some (n,r) ->
  (within p n (length x - length r) = false \/ (N.of_nat a < n)%N \/
    (exists d t, literal p w x = Some (d,t) /\ b < length d)) ->
  checked_literal loc p a b w x = Exceeded (oversize loc).
Proof.
  intros R C. unfold checked_literal. rewrite R.
  destruct (_ && _)%bool eqn:E; [|reflexivity]. rewrite andb_true_iff,N.leb_le in E.
  destruct C as [F|[A|(d&t&L&B)]]; [intuition congruence|lia|].
  now rewrite L,(proj2 (Nat.leb_gt _ _) B).
Qed.

Definition sized p largest a b why :=
  supporting_range p /\ resource_limits p largest a why /\
  (largest <= b \/ why) /\ ((N.of_nat largest <= 2^62-1)%N \/ why).
Theorem largest_literal loc p largest a b why w x n r data rest :
  sized p largest a b why -> ~ why ->
  raw_integer w x = Some (n,r) -> length x - length r <= 10 ->
  (n <= N.of_nat largest)%N -> length data <= largest ->
  literal unlimited w x = Some (data,rest) ->
  checked_literal loc p a b w x = Content data rest.
Proof.
  intros [S [[_ [_ [_ A]]] [B V]]] W R K Z D L.
  destruct A as [A|A], B as [B|B], V as [V|V]; try contradiction.
  assert (I := range_62 p w x n r S R ltac:(lia) K).
  apply literal_limits. exists n,r. split; [assumption|].
  assert (U : integer unlimited w x = Some (n,r)) by (unfold integer; now rewrite R).
  split.
  - unfold integer in I. rewrite R in I. destruct (within _ _ _); congruence.
  - split; [lia|]. split; [lia|]. destruct x as [|h xs]; [discriminate|]. cbn [literal] in L |- *. rewrite U in L. now rewrite I.
Qed.

(** A finite prefix of an open unidirectional stream. The tail can
    include a partial next instruction. No frame lengths are inserted. *)
Inductive sequence {A} (read : bytes -> option (A * bytes)) :
    bytes -> list A -> bytes -> Prop :=
| empty_seq r : sequence read r [] r
| next_seq x y a xs r : read x = Some (a,y) ->
    sequence read y xs r -> sequence read x (a::xs) r.

Lemma unframed {A} (read : bytes -> option (A * bytes)) chunks xs tail :
  stable read -> Forall2 (fun x a => read x = Some (a,[])) chunks xs ->
  sequence read (concat chunks ++ tail) xs tail.
Proof.
  intros S F. induction F as [|x a chunks xs E F IH]; cbn.
  - constructor.
  - rewrite <- app_assoc. econstructor; [apply (S x a [] E)|exact IH].
Qed.

Theorem typed_instructions p who seen id supported e input kind chunks cmds answers tail :
  (kind = H.Encoder /\ HFH3ControlWire.take_integer input = Some (2,concat chunks ++ tail) /\
    Forall2 (fun x a => read_instruction p x = Some (a,[])) chunks cmds \/
   kind = H.Decoder /\ HFH3ControlWire.take_integer input = Some (3,concat chunks ++ tail) /\
    Forall2 (fun x a => read_feedback p x = Some (a,[])) chunks answers) ->
  ~ H.occupied kind seen ->
  H.read_type supported e input = H.Typed kind (concat chunks ++ tail) /\
  H.register who seen id kind (H.Added ((id,kind)::seen)) /\
  match kind with
  | H.Encoder => sequence (read_instruction p) (concat chunks ++ tail) cmds tail
  | H.Decoder => sequence (read_feedback p) (concat chunks ++ tail) answers tail
  | _ => False
  end.
Proof.
  intros [[-> [T F]]|[-> [T F]]] A; unfold H.read_type; rewrite T;
    split; [reflexivity|split; [constructor; intros _; exact A|]|
            reflexivity|split; [constructor; intros _; exact A|]].
  - apply unframed; [apply instruction_stable|exact F].
  - apply unframed; [apply feedback_stable|exact F].
Qed.

Theorem incoming_feedback who seen id supported e fs tail :
  ~ H.occupied H.Decoder seen ->
  let payload := concat (map write_feedback fs) ++ tail in
  H.read_type supported e (x03::payload) = H.Typed H.Decoder payload /\
  H.register who seen id H.Decoder (H.Added ((id,H.Decoder)::seen)) /\
  sequence (read_feedback unlimited) payload fs tail.
Proof.
  intros A payload. apply (typed_instructions unlimited who seen id supported e
    (x03::payload) H.Decoder (map write_feedback fs) [] fs tail); [|exact A].
  right. split; [reflexivity|]. split; [reflexivity|].
  clear payload. induction fs as [|f fs IH]; constructor; [|assumption].
  rewrite <- (app_nil_r (write_feedback f)). apply feedback_roundtrip.
Qed.

(** Admission is atomic with the producer: pressure leaves the batch
    uncommitted. The existing queue can still drain. *)
Definition enqueue bound (pending batch : bytes) (choice : P.relief) :=
  if length pending + length batch <=? bound
  then (pending ++ batch,None) else (pending,Some choice).
Theorem pending_bound bound pending batch choice :
  length pending <= bound ->
  let '(out,action) := enqueue bound pending batch choice in
  length out <= bound /\
  P.backpressure (length pending + length batch) bound action /\
  (action = None /\ out = pending ++ batch \/
   bound < length pending + length batch /\ out = pending /\ action = Some choice).
Proof.
  intros L. unfold enqueue,P.backpressure.
  destruct (_ <=? _) eqn:E.
  - apply Nat.leb_le in E. rewrite length_app. intuition lia.
  - apply Nat.leb_gt in E. intuition discriminate.
Qed.

Theorem feedback_pressure bound pending fs choice :
  bound < length pending + length (concat (map write_feedback fs)) ->
  enqueue bound pending (concat (map write_feedback fs)) choice = (pending,Some choice).
Proof. intros L. unfold enqueue. now rewrite (proj2 (Nat.leb_gt _ _) L). Qed.

(** Appendix C with EID 8410. Index search is in increasing order.
    The caller can further restrict insertions with its own policy. *)
Fixpoint first_match (test : field -> bool) (rows : list field) :=
  match rows with
  | [] => None
  | f :: rest => if test f then Some 0 else option_map S (first_match test rest)
  end.
Lemma match_found test rows i :
  first_match test rows = Some i ->
  exists f, nth_error rows i = Some f /\ test f = true.
Proof.
  revert i. induction rows as [|f rows IH]; intros i; cbn; [discriminate|].
  destruct (test f) eqn:E.
  - intros [= <-]. exists f. auto.
  - destruct (first_match test rows) as [k|]; [|discriminate].
    intros [= <-]. apply (IH k). reflexivity.
Qed.
Definition find_dynamic t test :=
  option_map (Nat.add (dropped t)) (first_match test (entries t)).
Definition at_base b i := if i <? b then Before (b - S i) else After (i-b).
Theorem at_base_correct b i : dynamic_index b (at_base b i) = Some i.
Proof.
  unfold at_base. destruct (i <? b) eqn:E; cbn [dynamic_index relative].
  - apply Nat.ltb_lt in E. unfold relative. rewrite (proj2 (Nat.ltb_lt (b - S i) b) ltac:(lia)). f_equal; lia.
  - apply Nat.ltb_ge in E. f_equal; lia.
Qed.
Definition by_name (f g : field) := bytes_eqb (fst f) (fst g).
Definition by_value f g := by_name f g && bytes_eqb (snd f) (snd g).
Record choice := Chosen { change : option instruction; repr : line; updated : table }.
Definition encode_one (policy : table -> field -> bool) b t f :=
  match first_match (by_value f) qpack_static with
  | Some i => Chosen None (Indexed (Static i)) t
  | None =>
    match find_dynamic t (by_value f) with
    | Some i => Chosen None (Indexed (at_base b i)) t
    | None =>
      let '(cmd,l) :=
        match first_match (by_name f) qpack_static with
        | Some i => (WithName true i (snd f),Named false (Static i) (snd f))
        | None =>
          match find_dynamic t (by_name f) with
          | Some i => (WithName false (inserted t - S i) (snd f),
                       Named false (at_base b i) (snd f))
          | None => (Insert f,Literal false f)
          end
        end in
      if policy t f && (cost f <=? capacity t) then
        Chosen (Some cmd) (Indexed (at_base b (inserted t))) (append t f)
      else Chosen None l t
    end
  end.
Definition bump b n l :=
  match referral b l with Some i => Nat.max n (S i) | None => n end.
Record buffers := Buffers { commands : list instruction; body : list line; ric : nat }.
Fixpoint single_pass policy b t n (fs : list field) :=
  match fs with
  | [] => Buffers [] [] n
  | f :: rest =>
    let c := encode_one policy b t f in
    let r := single_pass policy b (updated c) (bump b n (repr c)) rest in
    Buffers (match change c with Some cmd => cmd :: commands r | None => commands r end)
            (repr c :: body r) (ric r)
  end.
Theorem pass_count policy b t n fs :
  let r := single_pass policy b t n fs in
  ric r = Nat.max n (required b (body r)).
Proof.
  revert t n. induction fs as [|f fs IH]; intros t n.
  - cbn [single_pass ric body required references minimum fold_right]. lia.
  - cbn [single_pass ric body]. rewrite IH.
    unfold bump,required,minimum. cbn [references].
    destruct (referral _ _); cbn [fold_right]; lia.
Qed.
Definition write_delta (sign : bool) d :=
  prefixed (if sign then 128%N else 0%N) 7 (N.of_nat d).
Definition wire_base n b := if n =? 0 then 0 else b.
Definition prefix_bytes max n b :=
  let '(sign,d) := sign_delta n (wire_base n b) in
  prefixed 0%N 8 (N.of_nat (encode_required max n)) ++ write_delta sign d.
Definition encode_sample policy t fs :=
  let r := single_pass policy (inserted t) t 0 fs in
  (commands r,prefix_bytes (maximum t) (ric r) (inserted t),body r).
Theorem emitted_prefix policy t fs :
  let '(cmds,header,ls) := encode_sample policy t fs in
  header = prefix_bytes (maximum t) (required (inserted t) ls) (inserted t).
Proof.
  unfold encode_sample. pose proof (pass_count policy (inserted t) t 0 fs) as C.
  cbn [Nat.max] in C. now rewrite C.
Qed.
Theorem no_dynamic max b : prefix_bytes max 0 b = [x00;x00].
Proof. reflexivity. Qed.

Lemma delta_read sign d rest :
  number unlimited 7 (write_delta sign d ++ rest) = Some (d,rest) /\
  flag (hd x00 (write_delta sign d ++ rest)) 7 = sign.
Proof.
  split.
  - unfold write_delta. apply prefixed_number; [lia|].
    apply tag_payload; destruct sign; vm_compute; congruence.
  - unfold write_delta,prefixed. cbn [app hd].
    assert (L : (N.min (N.of_nat d) (N.pred (2 ^ N.of_nat 7)) < 128)%N).
    { change (N.min (N.of_nat d) 127 < 128)%N. lia. }
    destruct (digit _ L) as [F [_ [T _]]]. destruct sign; assumption.
Qed.

Theorem prefix_roundtrip t id n b rest ls :
  reconstruct (maximum t) (inserted t) (encode_required (maximum t) n) = Some n ->
  read_lines unlimited (length rest) rest = Some ls ->
  parse_section unlimited t id (prefix_bytes (maximum t) n b ++ rest) =
    Some (SectionData id n (wire_base n b) ls).
Proof.
  intros R L. unfold prefix_bytes,parse_section.
  pose proof (sent_base n (wire_base n b)) as B.
  destruct (sign_delta n _) as [s d]. rewrite <- app_assoc.
  rewrite prefixed_number by (try lia; apply tag_payload; vm_compute; congruence).
  destruct (delta_read s d rest) as [D F].
  destruct (write_delta s d ++ rest) as [|h xs]; [discriminate|].
  cbn [hd] in F. now rewrite R,D,F,B,L.
Qed.
