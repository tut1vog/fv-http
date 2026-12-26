(** RFC 9204 §§4.1, 4.3–4.5. A single instruction per invocation.
    The H bit is immediately above the length prefix. Field sections
    below are complete blocks; instruction streams can continue. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFQpackTable HFQpackSection HFQpackState HFHpackWire.
Import ListNotations.

Definition number p k x :=
  option_map (fun z => (N.to_nat (fst z),snd z)) (integer p k x).
Theorem number_shorter p k x n y :
  number p k x = Some (n,y) -> length y < length x.
Proof.
  unfold number. destruct (integer p k x) as [[v t]|] eqn:E; [|discriminate].
  intros H. injection H as _ <-. exact (consumed _ _ _ _ _ E).
Qed.

Definition index_line (build : nat -> line) p k x :=
  option_map (fun z => (build (fst z),snd z)) (number p k x).
Definition name_line (build : nat -> reference) never p k x :=
  match number p k x with
  | Some (i,mid) =>
    option_map (fun z => (Named never (build i) (fst z), snd z)) (literal p 7 mid)
  | None => None
  end.
Definition literal_line never p x :=
  match literal p 3 x with
  | Some (n,mid) =>
    option_map (fun z => (Literal never (n,fst z), snd z)) (literal p 7 mid)
  | None => None
  end.

Definition read_line p (x : bytes) :=
  match x with
  | [] => None
  | b :: _ =>
    if flag b 7 then index_line (fun i => Indexed (if flag b 6 then Static i else Before i)) p 6 x
    else if flag b 6 then name_line (if flag b 4 then Static else Before) (flag b 5) p 4 x
    else if flag b 5 then literal_line (flag b 4) p x
    else if flag b 4 then index_line (fun i => Indexed (After i)) p 4 x
    else name_line After (flag b 3) p 3 x
  end.

Lemma index_shorter build p k x l y :
  index_line build p k x = Some (l,y) -> length y < length x.
Proof.
  unfold index_line. destruct (number p k x) as [[i rest]|] eqn:E; [|discriminate].
  intros H. injection H as _ <-. exact (number_shorter _ _ _ _ _ E).
Qed.
Lemma name_shorter build never p k x l y :
  name_line build never p k x = Some (l,y) -> length y < length x.
Proof.
  unfold name_line. destruct (number p k x) as [[i rest]|] eqn:E; [|discriminate].
  destruct (literal p 7 rest) as [[v tail]|] eqn:T; [|discriminate].
  intros H. injection H as _ <-. apply number_shorter in E. apply literal_shorter in T. cbn. lia.
Qed.
Lemma literal_line_shorter never p x l y :
  literal_line never p x = Some (l,y) -> length y < length x.
Proof.
  unfold literal_line. destruct (literal p 3 x) as [[n rest]|] eqn:E; [|discriminate].
  destruct (literal p 7 rest) as [[v tail]|] eqn:T; [|discriminate].
  intros H. injection H as _ <-. apply literal_shorter in E. apply literal_shorter in T. cbn. lia.
Qed.
Theorem read_line_shorter p x l y :
  read_line p x = Some (l,y) -> length y < length x.
Proof.
  destruct x as [|b x]; [discriminate|].
  cbn [read_line]. destruct (flag b 7); [apply index_shorter|].
  destruct (flag b 6); [apply name_shorter|]. destruct (flag b 5); [apply literal_line_shorter|].
  destruct (flag b 4); [apply index_shorter|apply name_shorter].
Qed.

Fixpoint read_lines p fuel (x : bytes) : option (list line) :=
  match x with
  | [] => Some []
  | _ =>
    match fuel with
    | 0 => None
    | S k =>
      match read_line p x with
      | None => None
      | Some (l,rest) => option_map (cons l) (read_lines p k rest)
      end
    end
  end.

Inductive parses p : bytes -> list line -> Prop :=
| no_more : parses p [] []
| one_more x l rest ls :
    read_line p x = Some (l,rest) -> parses p rest ls -> parses p x (l :: ls).

Theorem enough_fuel p x ls :
  parses p x ls -> forall k, length x <= k -> read_lines p k x = Some ls.
Proof.
  induction 1 as [|x l rest ls R T IH]; intros k L; [destruct k; reflexivity|].
  pose proof (read_line_shorter _ _ _ _ R).
  destruct k; [lia|]. destruct x; [discriminate|].
  cbn [read_lines]. rewrite R,IH by lia. reflexivity.
Qed.
Theorem lines_sound p k x ls :
  read_lines p k x = Some ls -> parses p x ls.
Proof.
  revert x ls. induction k as [|k IH]; intros [|b x] ls;
    cbn [read_lines]; try discriminate; try solve [intros E; injection E as <-; constructor].
  destruct (read_line p (b :: x)) as [[l rest]|] eqn:E; [|discriminate].
  destruct (read_lines p k rest) as [tail|] eqn:T; [|discriminate].
  intros H. injection H as <-. econstructor; [exact E|eapply IH; exact T].
Qed.

Definition parse_section p t id x :=
  match number p 8 x with
  | Some (encoded,b :: tail) =>
    match reconstruct (maximum t) (inserted t) encoded, number p 7 (b :: tail) with
    | Some count, Some (delta,rest) =>
      match section_base count (flag b 7) delta, read_lines p (length rest) rest with
      | Some base', Some ls => Some (SectionData id count base' ls)
      | _,_ => None
      end
    | _,_ => None
    end
  | _ => None
  end.
Definition decompress p t id x policy :=
  match parse_section p t id x with
  | Some s => decode_section t policy s
  | None => Failed
  end.

Definition read_instruction p (x : bytes) :=
  match x with
  | [] => None
  | b :: _ =>
    if flag b 7 then
      match number p 6 x with
      | Some (i,rest) =>
          option_map (fun z => (WithName (flag b 6) i (fst z), snd z)) (literal p 7 rest)
      | _ => None
      end
    else if flag b 6 then
      match literal p 5 x with
      | Some (n,rest) =>
          option_map (fun z => (Insert (n,fst z),snd z)) (literal p 7 rest)
      | _ => None
      end
    else option_map (fun z => ((if flag b 5 then SetCapacity else Duplicate) (fst z),snd z))
                    (number p 5 x)
  end.
Definition read_feedback p (x : bytes) :=
  match x with
  | [] => None
  | b :: _ =>
    let f := if flag b 7 then Ack else if flag b 6 then Cancel else Increment in
    option_map (fun z => (f (fst z),snd z)) (number p (if flag b 7 then 7 else 6) x)
  end.
Definition encoder_input p t x :=
  match read_instruction p x with
  | Some (cmd,tail) => option_map (fun t' => (t',tail)) (apply_instruction t cmd)
  | None => None
  end.
Definition decoder_input p e x :=
  match read_feedback p x with
  | Some (f,tail) => option_map (fun e' => (e',tail)) (respond e f)
  | None => None
  end.

Definition integer_range (p : limits) :=
  match value_limit p with
  | None => True
  | Some n => (2 ^ 62 - 1 <= n)%N
  end.
Definition resource_limits p largest string_limit (why : Prop) :=
  integer_range p /\
  (exists n, value_limit p = Some n) /\ (exists k, byte_limit p = Some k) /\
  (largest <= string_limit \/ why).

Inductive location := RequestStream | Encoding | Decoding.
Inductive scope := Stream | Connection.
Definition oversize where_ :=
  match where_ with
  | RequestStream => (Stream, DecompressionFailed)
  | Encoding => (Connection,EncoderStreamError)
  | Decoding => (Connection,DecoderStreamError)
  end.

Theorem wire_order p t id x policy fs :
  decompress p t id x policy = Decoded fs ->
  exists s, parse_section p t id x = Some s /\
    Forall2 (fun l f => materialize t (base s) l = Some f) (lines s) fs.
Proof.
  unfold decompress. destruct (parse_section p t id x) as [s|]; [|discriminate].
  intros H. exists s. split; [reflexivity|]. exact (proj2 (proj2 (decode_valid _ _ _ _ H))).
Qed.
