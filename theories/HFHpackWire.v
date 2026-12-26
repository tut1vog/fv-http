(** RFC 7541 §5. Prefix integers, bit order, literal and Huffman strings.
    All inputs are complete encoded blocks. Truncation is a decoding
    error at this boundary. N avoids unary expansion of decoded values. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes HpackTables.
Import ListNotations.

Record limits := Bound { value_limit : option N; byte_limit : option nat }.
Definition unlimited := Bound None None.
Definition within (p : limits) (n : N) (size : nat) :=
  (match value_limit p with None => true | Some v => N.leb n v end) &&
  (match byte_limit p with None => true | Some v => Nat.leb size v end).

Definition octet b := N.of_nat (bnat b).
Definition flag b k := N.testbit (octet b) k.

Fixpoint rest_integer (x : bytes) (acc weight : N) :=
  match x with
  | [] => None
  | b :: tail =>
      let value := (acc + weight * (octet b mod 128))%N in
      if flag b 7 then rest_integer tail value (weight * 128)%N
      else Some (value,tail)
  end.

Definition raw_integer (width : nat) x :=
  match x with
  | [] => None
  | b :: tail =>
      if (1 <=? width) && (width <=? 8) then
        let modulus := (2 ^ N.of_nat width)%N in
        let low := (octet b mod modulus)%N in
        if N.eqb low (N.pred modulus) then rest_integer tail low 1
        else Some (low,tail)
      else None
  end.
Definition integer p width x :=
  match raw_integer width x with
  | Some (n,tail) => if within p n (length x - length tail) then Some (n,tail) else None
  | None => None
  end.

Theorem excess p w x n y :
  raw_integer w x = Some (n,y) ->
  within p n (length x - length y) = false -> integer p w x = None.
Proof. intros R E. unfold integer. rewrite R,E. reflexivity. Qed.

Theorem limits_only p w x n y :
  integer p w x = Some (n,y) ->
  raw_integer w x = Some (n,y) /\ within p n (length x - length y) = true.
Proof.
  unfold integer. destruct (raw_integer w x) as [[m t]|]; [|discriminate].
  destruct (within p m _) eqn:E; [|discriminate]. intros H. injection H as <- <-. auto.
Qed.

Lemma rest_shorter x a b n y : rest_integer x a b = Some (n,y) -> length y < length x.
Proof.
  revert a b. induction x as [|h t IH]; intros a b; [discriminate|].
  cbn [rest_integer]. destruct (flag h 7).
  - intros H. specialize (IH _ _ H). cbn [length]. lia.
  - intros H. injection H as _ <-. cbn [length]. lia.
Qed.

Theorem consumed p w x n y : integer p w x = Some (n,y) -> length y < length x.
Proof.
  intros H. apply limits_only in H as [H _].
  destruct x as [|b t]; [discriminate|]. unfold raw_integer in H.
  destruct (_ && _) eqn:E; [|discriminate]. destruct (N.eqb _ _) eqn:D.
  - apply rest_shorter in H. cbn [length]. lia.
  - injection H as _ <-. cbn [length]. lia.
Qed.

Example ten : integer unlimited 5 [x0a] = Some (10%N,[]).
Proof. reflexivity. Qed.
Example extended : integer unlimited 5 [x1f;x9a;x0a] = Some (1337%N,[]).
Proof. reflexivity. Qed.
Example full_byte : integer unlimited 8 [x2a] = Some (42%N,[]).
Proof. reflexivity. Qed.
Example length_cap : integer (Bound None (Some 2)) 5 [x1f;x80;x00] = None.
Proof. reflexivity. Qed.
Example value_cap : integer (Bound (Some 1336%N) None) 5 [x1f;x9a;x0a] = None.
Proof. reflexivity. Qed.

Definition bits (b : byte) := map (flag b) [7%N;6%N;5%N;4%N;3%N;2%N;1%N;0%N].

Inductive trie := Empty | Leaf (i : nat) | Fork (zero one : trie).
Fixpoint add (code : list bool) i t :=
  match code with
  | [] => Leaf i
  | bit :: rest =>
      let '(a,b) := match t with Fork l r => (l,r) | _ => (Empty,Empty) end in
      if bit then Fork a (add rest i b) else Fork (add rest i a) b
  end.
Fixpoint install (xs : list (list bool)) i t :=
  match xs with
  | [] => t
  | h :: tail => install tail (S i) (add h i t)
  end.
Definition tree := Eval vm_compute in install huff_table 0 Empty.

Fixpoint find_code t (bs : list bool) :=
  match bs with
  | [] => match t with Leaf i => Some i | _ => None end
  | b :: tail => match t with
    | Fork l r => find_code (if b then r else l) tail
    | _ => None end
  end.
Theorem all_codes :
  map (find_code tree) huff_table = map (@Some nat) (seq 0 257).
Proof. vm_compute. reflexivity. Qed.

Definition padding (unfinished : nat) (ones : bool) := (unfinished <=? 7) && ones.
Fixpoint read_bits t unfinished ones (bs : list bool) (acc : bytes) :=
  match bs with
  | [] => if padding unfinished ones then Some (rev acc) else None
  | b :: tail =>
    match t with
    | Fork l r =>
      match (if b then r else l) with
      | Empty => None
      | Leaf i =>
        match Byte.of_nat i with
        | None => None
        | Some c => read_bits tree 0 true tail (c :: acc)
        end
      | Fork a z => read_bits (Fork a z) (S unfinished) (ones && b) tail acc
      end
    | _ => None
    end
  end.
Definition huffman x := read_bits tree 0 true (flat_map bits x) [].

Theorem long_padding t n ok acc : 7 < n -> read_bits t n ok [] acc = None.
Proof. intros H. cbn [read_bits]. unfold padding. rewrite (proj2 (Nat.leb_gt _ _) H). reflexivity. Qed.
Theorem bad_padding t n acc : read_bits t n false [] acc = None.
Proof. cbn [read_bits]. unfold padding. rewrite andb_false_r. reflexivity. Qed.
Theorem eos_forbidden tail acc : read_bits tree 0 true (repeat true 30 ++ tail) acc = None.
Proof. reflexivity. Qed.

(** Check the binary length against actual available bytes before
    converting to a list index. The length counts encoded octets. *)
Definition literal p (prefix : nat) (x : bytes) :=
  match x, integer p prefix x with
  | h :: _, Some (n,rest) =>
      if N.leb n (N.of_nat (length rest)) then
        let encoded := firstn (N.to_nat n) rest in
        match (if flag h (N.of_nat prefix) then huffman encoded else Some encoded) with
        | Some v => Some (v,skipn (N.to_nat n) rest)
        | None => None end
      else None
  | _,_ => None
  end.

Theorem literal_shorter p w x s y :
  literal p w x = Some (s,y) -> length y < length x.
Proof.
  unfold literal. destruct x as [|b xs]; [discriminate|].
  destruct (integer p w (b::xs)) as [[n t]|] eqn:E; [|discriminate].
  destruct (N.leb _ _); [|discriminate].
  destruct (if flag _ _ then _ else _) as [v|]; [|discriminate].
  intros H. injection H as _ <-. rewrite length_skipn. apply consumed in E. lia.
Qed.

Example invalid_eos : huffman [xff;xff;xff;xff] = None.
Proof. reflexivity. Qed.
Example padding_overrun : huffman [xff] = None.
Proof. reflexivity. Qed.
Example wrong_suffix : huffman [x18] = None.
Proof. reflexivity. Qed.
Example one_letter : literal unlimited 7 [x81;x1f;x42] = Some ([x61],[x42]).
Proof. reflexivity. Qed.
