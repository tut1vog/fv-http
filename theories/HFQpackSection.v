(** RFC 9204 §§2, 3.2.4–6, 4.5. EID 8410: the highest absolute
    reference contributes its successor, for both dynamic name and
    indexed field references. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec QpackStatic HFQpackTable.
Import ListNotations.

Definition encode_required max count :=
  if count =? 0 then 0 else S (count mod (2 * (max / 32))).
Definition reconstruct max total encoded :=
  let slots := max / 32 in
  let period := 2 * slots in
  match encoded with
  | 0 => Some 0
  | S residue =>
      if residue <? period then
        let bound := total + slots in
        let candidate := bound / period * period + residue in
        let result := if bound <? candidate then candidate - period else candidate in
        if result =? 0 then None else Some result
      else None
  end.
Definition section_base count (sign : bool) delta :=
  if sign then
    if delta <? count then Some (count - S delta) else None
  else Some (count + delta).

Theorem invalid_base count delta :
  count <= delta -> section_base count true delta = None.
Proof. intros H. apply Nat.ltb_ge in H. unfold section_base. rewrite H. reflexivity. Qed.

Theorem no_reference_base delta :
  section_base 0 false delta = Some delta.
Proof. reflexivity. Qed.

Theorem zero_code max total encoded :
  reconstruct max total encoded = Some 0 <-> encoded = 0.
Proof.
  destruct encoded as [|r]; [intuition|].
  unfold reconstruct. cbn [Nat.add].
  destruct (_ <? _); [|intuition discriminate].
  match goal with |- context[if ?x =? 0 then _ else _] => destruct (x =? 0) eqn:E end.
  - intuition discriminate.
  - apply Nat.eqb_neq in E. intuition congruence.
Qed.

Theorem zero_table max total e :
  max < 32 -> e <> 0 -> reconstruct max total e = None.
Proof.
  intros M E. destruct e; [contradiction|]. unfold reconstruct.
  rewrite Nat.div_small by exact M. rewrite Nat.mul_0_r. rewrite (proj2 (Nat.ltb_ge e 0) ltac:(lia)).
  reflexivity.
Qed.

Inductive reference :=
| Static (i : nat)
| Before (i : nat)
| After (i : nat).
Inductive line :=
| Indexed (r : reference)
| Named (never : bool) (r : reference) (value : bytes)
| Literal (never : bool) (f : field).

Definition dynamic_index base r : option nat :=
  match r with
  | Static _ => None
  | Before i => relative base i
  | After i => Some (base + i)
  end.

Definition referral base l :=
  match l with
  | Indexed r | Named _ r _ => dynamic_index base r
  | Literal _ _ => None
  end.
Fixpoint references base lines :=
  match lines with
  | [] => []
  | l :: rest =>
    match referral base l with
    | Some n => n :: references base rest
    | None => references base rest
    end
  end.
Definition minimum (refs : list nat) :=
  fold_right (fun i acc => Nat.max (S i) acc) 0 refs.
Definition required base lines := minimum (references base lines).

Theorem minimum_spec refs n :
  minimum refs <= n <-> forall i, In i refs -> i < n.
Proof.
  induction refs as [|x xs IH]; cbn [minimum fold_right In] in *.
  - intuition lia.
  - rewrite Nat.max_lub_iff, IH. split.
    + intros [L H] i [E|I0]; [lia|auto].
    + intros H. split; [apply (H x); auto|]. intros i I0. apply H. auto.
Qed.

Theorem dynamic_name_count base r n i v ls :
  dynamic_index base r = Some i ->
  required base (Named n r v :: ls) = Nat.max (S i) (required base ls).
Proof. intros H. unfold required. cbn [references referral]. rewrite H. reflexivity. Qed.
Theorem dynamic_field_count base r i ls :
  dynamic_index base r = Some i ->
  required base (Indexed r :: ls) = Nat.max (S i) (required base ls).
Proof. intros H. unfold required. cbn [references referral]. rewrite H. reflexivity. Qed.

Definition fetch t base r :=
  match r with
  | Static i => rfc_sget i
  | _ => match dynamic_index base r with Some i => lookup t i | None => None end
  end.
Definition materialize t base l :=
  match l with
  | Literal _ f => Some f
  | Indexed r => fetch t base r
  | Named _ r v => option_map (fun f => (fst f,v)) (fetch t base r)
  end.

Fixpoint expand t base lines : option (list field) :=
  match lines with
  | [] => Some []
  | l :: rest =>
    match materialize t base l, expand t base rest with
    | Some f, Some fs => Some (f :: fs)
    | _,_ => None
    end
  end.

Theorem preserves_order t b lines fields :
  expand t b lines = Some fields <->
  Forall2 (fun l f => materialize t b l = Some f) lines fields.
Proof.
  split.
  - revert fields. induction lines as [|l rest IH]; intros fields E.
    + injection E as <-. constructor.
    + cbn [expand] in E. destruct (materialize t b l) eqn:M; [|discriminate].
      destruct (expand t b rest) eqn:T; [|discriminate].
      injection E as <-. constructor; [exact M|]. apply IH. reflexivity.
  - induction 1 as [|l f ls fs H _ IH]; [reflexivity|].
    cbn [expand]. rewrite H,IH. reflexivity.
Qed.

Theorem live_reference t base lines fields i :
  expand t base lines = Some fields -> In i (references base lines) ->
  dropped t <= i < inserted t.
Proof.
  intros H. apply preserves_order in H.
  induction H as [|l f ls fs X _ IH]; [inversion 1|].
  cbn [references]. destruct (referral base l) as [a|] eqn:A; [|exact IH].
  intros [E|R]; [subst a|auto].
  destruct l as [r|n r v|]; [| |discriminate];
    destruct r; try discriminate;
    cbn [materialize fetch] in X; cbn [referral] in A; rewrite A in X;
    destruct (lookup t i) eqn:L; try discriminate; eapply resident; exact L.
Qed.

Theorem evicted_failure t base ls i :
  In i (references base ls) -> i < dropped t -> expand t base ls = None.
Proof.
  intros I0 L. destruct (expand t base ls) eqn:E; [|reflexivity].
  pose proof (live_reference _ _ _ _ _ E I0). lia.
Qed.

Record section := SectionData {
  stream : nat; ric : nat; base : nat; lines : list line
}.
Definition refs s := references (base s) (lines s).
Definition needed s := minimum (refs s).
Inductive disposition := Wait | Failed | Decoded (fields : list field).
Definition decode_section t (reject_high : bool) s :=
  if inserted t <? ric s then Wait else
  if (ric s <? needed s) || (reject_high && (needed s <? ric s)) then Failed else
  match expand t (base s) (lines s) with
  | Some fs => Decoded fs
  | None => Failed
  end.

Definition from_prefix t stream_id encoded sign delta ls reject_high :=
  match reconstruct (maximum t) (inserted t) encoded with
  | None => Failed
  | Some count =>
    match section_base count sign delta with
    | None => Failed
    | Some b => decode_section t reject_high (SectionData stream_id count b ls)
    end
  end.

Theorem below_minimum t policy s :
  ric s <= inserted t -> ric s < needed s ->
  decode_section t policy s = Failed.
Proof.
  intros A B0. apply Nat.ltb_ge in A. apply Nat.ltb_lt in B0.
  unfold decode_section. rewrite A,B0. reflexivity.
Qed.

Theorem out_of_declaration t policy s i :
  ric s <= inserted t -> In i (refs s) -> ric s <= i ->
  decode_section t policy s = Failed.
Proof.
  intros A I0 B0. apply below_minimum; [exact A|].
  unfold needed. apply Nat.nle_gt. rewrite minimum_spec. intros H. specialize (H i I0). lia.
Qed.

Theorem higher_choice t s fs :
  ric s <= inserted t -> needed s < ric s ->
  expand t (base s) (lines s) = Some fs ->
  decode_section t true s = Failed /\ decode_section t false s = Decoded fs.
Proof.
  intros A L E. apply Nat.ltb_ge in A.
  assert (P : (ric s <? needed s) = false) by (apply Nat.ltb_ge; lia).
  apply Nat.ltb_lt in L. unfold decode_section. rewrite A,P,L,E. auto.
Qed.

Theorem decode_valid t policy s fs :
  decode_section t policy s = Decoded fs ->
  needed s <= ric s /\ ric s <= inserted t /\
  Forall2 (fun l f => materialize t (base s) l = Some f) (lines s) fs.
Proof.
  unfold decode_section. destruct (inserted t <? ric s) eqn:E; [discriminate|].
  destruct (ric s <? needed s) eqn:R; [discriminate|].
  destruct (_ || _); [discriminate|].
  destruct (expand _ _ _) eqn:X; [|discriminate].
  intros H. injection H as <-. split; [apply Nat.ltb_ge; exact R|].
  split; [apply Nat.ltb_ge; exact E|]. apply preserves_order. exact X.
Qed.

Definition never_index l :=
  match l with Indexed _ => false | Named n _ _ | Literal n _ => n end.
Inductive outgoing := QPACK (l : line) | HPACK (never_literal : bool) | Other (indexed : bool).
Definition protect l out :=
  never_index l = true ->
  match out with
  | QPACK l' => never_index l' = true
  | HPACK n => n = true
  | Other indexed => indexed = false
  end.

Theorem no_reindex l r :
  never_index l = true -> ~ protect l (QPACK (Indexed r)).
Proof. intros N P. specialize (P N). discriminate. Qed.
Theorem hpack_protection l :
  never_index l = true -> ~ protect l (HPACK false).
Proof. intros N P. specialize (P N). discriminate. Qed.
