(** RFC 7541 §§3, 7.3–7.4. A field consumer may retain only its
    accumulator. Results are committed only after successful completion. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes HFHpackWire HFHpackTable HFHpack HFHpackLimits.
Import ListNotations.

(** Bound the work spent on a single integer before decoding its value.
    [cut] checks at most the configured number of encoded octets. *)
Fixpoint cut fuel (x : bytes) :=
  match fuel, x with
  | S n, b::xs => if flag b 7 then cut n xs else true
  | _, _ => false
  end.

Lemma cut_complete x : forall a w n rest,
  rest_integer x a w = Some (n,rest) ->
  forall fuel, cut fuel x = true <-> length x - length rest <= fuel.
Proof.
  induction x as [|h xs IH]; intros a w n r E; [discriminate|].
  pose proof (rest_shorter _ _ _ _ _ E) as L.
  intros [|f]; [cbn [cut]; split; [discriminate|lia]|].
  cbn [rest_integer] in E. cbn [cut length]. destruct (flag h 7).
  - rewrite (IH _ _ _ _ E f). apply rest_shorter in E. lia.
  - injection E as _ <-. split; [intros; lia|reflexivity].
Qed.

Definition permitted_prefix width bound (x : bytes) :=
  match bound,x with
  | S fuel,b::xs =>
      let modulus := (2 ^ N.of_nat width)%N in
      if N.eqb (octet b mod modulus) (N.pred modulus)
      then cut fuel xs else true
  | _,_ => false end.

Definition checked_integer limit bound width x :=
  if permitted_prefix width bound x
  then integer (Bound (Some limit) (Some bound)) width x
  else None.

Theorem precheck_exact limit bound width x :
  checked_integer limit bound width x =
  integer (Bound (Some limit) (Some bound)) width x.
Proof.
  unfold checked_integer.
  destruct (integer _ _ _) as [[n r]|] eqn:E; [|now destruct (permitted_prefix _ _ _)].
  pose proof (accepted_integer _ _ _ _ _ _ E) as [_ B].
  pose proof (consumed _ _ _ _ _ E) as L.
  apply limits_only in E as [R _].
  destruct bound as [|f]; [lia|]. destruct x as [|b xs]; [discriminate|].
  cbn [raw_integer] in R. destruct (_ && _) in R; [|discriminate].
  cbn [permitted_prefix]. destruct (N.eqb _ _); [|reflexivity].
  rewrite (proj2 (cut_complete _ _ _ _ _ R f) ltac:(cbn [length] in B; apply rest_shorter in R; lia)). reflexivity.
Qed.


(** Keep unlimited configurations as mathematical models. A deployed
    [bounded] policy takes the guarded branch for all four uses. *)
Definition guarded l w x :=
  match value_limit l, byte_limit l with
  | Some n, Some k => checked_integer n k w x
  | _,_ => integer l w x end.
Lemma guarded_exact l w x : guarded l w x = integer l w x.
Proof. destruct l as [[n|] [k|]]; try reflexivity. apply precheck_exact. Qed.

Definition guarded_literal p (prefix : nat) (x : bytes) :=
  match x, guarded p prefix x with
  | h :: _, Some (n,rest) =>
      if N.leb n (N.of_nat (length rest)) then
        let encoded := firstn (N.to_nat n) rest in
        match (if flag h (N.of_nat prefix) then huffman encoded else Some encoded) with
        | Some v => Some (v,skipn (N.to_nat n) rest)
        | None => None end
      else None
  | _,_ => None
  end.
Definition guarded_name p t width x :=
  match guarded (index_bound p) width x with
  | Some (N0,y) => guarded_literal (name_bound p) 7 y
  | Some (i,y) => option_map (fun f => (fst f,y)) (lookup t i)
  | None => None
  end.
Definition guarded_field p t h tail : option (marked * bytes) :=
  let x := h :: tail in
  if flag h 7 then
    match guarded (index_bound p) 7 x with
    | Some (i,y) => option_map (fun f => ((f,Indexed),y)) (lookup t i)
    | None => None end
  else
    let inc := flag h 6 in
    match guarded_name p t (if inc then 6 else 4) x with
    | Some (k,y) =>
        option_map (fun v => (((k,fst v),if inc then Incremental
                   else if flag h 4 then Never else Without),snd v))
                   (guarded_literal (value_bound p) 7 y)
    | None => None end.

Lemma guarded_literal_exact l w x : guarded_literal l w x = literal l w x.
Proof. unfold guarded_literal,literal. destruct x; [reflexivity|]. now rewrite guarded_exact. Qed.
Lemma guarded_name_exact p t w x : guarded_name p t w x = name p t w x.
Proof.
  unfold guarded_name,name. rewrite guarded_exact.
  destruct (integer _ _ _) as [[[|i] y]|]; try reflexivity. apply guarded_literal_exact.
Qed.
Lemma guarded_field_exact p t h xs : guarded_field p t h xs = read_field p t h xs.
Proof.
  unfold guarded_field,read_field. cbv zeta. rewrite guarded_exact,guarded_name_exact.
  destruct (flag h 7); [reflexivity|]. destruct (name _ _ _ _) as [[k y]|]; [|reflexivity].
  now rewrite guarded_literal_exact.
Qed.

Section Consumer.
Context {A : Type}.
Variable consume : A -> marked -> A.

(** [first] is the first capacity update, if any. Incremental updates
    to the table and application state occur in wire order. *)
Fixpoint fold_block fuel p maximum (start : bool) first t x (acc : A)
    : option (table * option N * A) :=
  match x, fuel with
  | [], _ => Some (t,first,acc)
  | _, 0 => None
  | h::tail, S n =>
    if update h then
      if start then
        match guarded (size_bound p) 5 x with
        | Some (k,y) =>
            if N.leb k maximum then
              fold_block n p maximum true
                (match first with None => Some k | Some a => Some a end)
                (resize k t) y acc
            else None
        | None => None end
      else None
    else match guarded_field p t h tail with
         | Some (f,y) => fold_block n p maximum false first
             (apply_field f t) y (consume acc f)
         | None => None end
  end.

Definition summarize first acc r :=
  (final r, match first with Some k => Some k | None => hd_error (changes r) end,
   fold_left consume (fields r) acc).

Theorem fold_parse fuel p maximum : forall start first t x acc,
  fold_block fuel p maximum start first t x acc =
  option_map (summarize first acc) (parse fuel p maximum start t x).
Proof.
  induction fuel as [|n IH]; intros s f t [|h xs] a;
    try (destruct f; reflexivity).
  cbn [fold_block parse]. destruct (update h).
  - destruct s; [|reflexivity].
    rewrite guarded_exact. destruct (integer _ _ _) as [[k y]|]; [|reflexivity].
    destruct (N.leb _ _); [|reflexivity]. rewrite IH.
    destruct (parse _ _ _ _ _ _); destruct f; reflexivity.
  - rewrite guarded_field_exact. destruct (read_field _ _ _ _) as [[m y]|]; [|reflexivity].
    rewrite IH. destruct (parse _ _ _ _ _ _); reflexivity.
Qed.

Definition read p c x acc :=
  match fold_block (length x) p (ceiling c) true None (current c) x acc with
  | Some (t,k,a) =>
    if obeys c (match k with Some n => [n] | None => [] end)
    then Some (Context t (ceiling c) (ceiling c),a) else None
  | None => None end.

Theorem same_result p c x acc :
  read p c x acc =
  option_map (fun r => (next c r, fold_left consume (fields r) acc)) (receive p c x).
Proof.
  unfold read, receive. rewrite fold_parse.
  destruct (parse _ _ _ _ _ _) as [[t [|k ks] fs]|]; [| |reflexivity]; unfold obeys; destruct (N.ltb _ _); cbn; try destruct (N.leb _ _); reflexivity.
Qed.
End Consumer.

Definition append_one (seen : list marked) f := seen ++ [f].
Lemma append_many fs seen : fold_left append_one fs seen = seen ++ fs.
Proof.
  revert seen. induction fs; intros seen; [now rewrite app_nil_r|].
  cbn [fold_left]. rewrite IHfs. unfold append_one. now rewrite <- app_assoc.
Qed.
Theorem prefix_kept p c x seen c' delivered :
  read append_one p c x seen = Some (c',delivered) ->
  exists r, receive p c x = Some r /\ delivered = seen ++ fields r.
Proof.
  rewrite same_result. destruct (receive p c x) as [r|]; [|discriminate].
  cbn [option_map]. intros E. injection E as _ <-. exists r. auto using append_many.
Qed.

From FvHttp Require Import Spec HpackTables.
Theorem joint_index t i : (i < 61 + length (entries t))%nat ->
  lookup t (N.of_nat (S i)) =
    if i <? 61 then nth_error static_table i else nth_error (entries t) (i-61).
Proof.
  intros H. unfold lookup. rewrite length_app,static_count.
  assert (L : (N.of_nat (S i) <= N.of_nat (61 + length (entries t)))%N) by lia.
  cbv zeta.
  destruct (N.leb _ _) eqn:B; [|apply N.leb_gt in B; exact (False_rect _ (N.lt_irrefl _ (N.le_lt_trans _ _ _ L B)))].
  rewrite Nat2N.inj_succ,N.pred_succ,Nat2N.id.
  assert (Z : (0 <? N.succ (N.of_nat i))%N = true) by (apply N.ltb_lt; lia). rewrite Z. cbn [andb].
  destruct (i <? 61) eqn:E.
  - apply Nat.ltb_lt in E. apply nth_error_app1. now rewrite static_count.
  - apply Nat.ltb_ge in E. rewrite nth_error_app2; now rewrite static_count.
Qed.

(** Optional application and encoder policies. The application supplies a
    lower bound on entropy and a source of eligible values. *)
Definition eligible (bits : bytes -> nat) minimum (values : list bytes) :=
  filter (fun v => minimum <=? bits v) values.
Theorem entropy_policy bits minimum values v :
  In v (eligible bits minimum values) <-> In v values /\ minimum <= bits v.
Proof. unfold eligible. now rewrite filter_In,Nat.leb_le. Qed.

Definition distinct (history : list field) name :=
  nodup (list_eq_dec Byte.byte_eq_dec)
    (map snd (filter (fun f => bytes_eqb (fst f) name) history)).
Definition select_form (limit : nat -> nat) history (f : field)
    (compare_table : table -> field -> form) t :=
  if limit (length (snd f)) <=? length (distinct history (fst f))
  then Never else compare_table t f.
Theorem bypass limit history f compare_table t :
  limit (length (snd f)) <= length (distinct history (fst f)) ->
  select_form limit history f compare_table t = Never.
Proof. intros H. unfold select_form. destruct (Nat.leb _ _) eqn:E; [reflexivity|apply Nat.leb_gt in E; exact (False_rect _ (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ H E)))]. Qed.
