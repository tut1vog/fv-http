(** * Range requests (RFC 9110 §14, §15.3.7, §15.5.17)

    - [parse_ranges u]: ranges-specifier = range-unit "=" range-set, with
      int-range, suffix-range; the unit compared case-insensitively.
      Numerals of any length (§14.1.2: no integer overflow; [nat]).
    - [resolve len s]: the bytes a range-spec selects in a representation
      of [len] bytes, if it is satisfiable (§14.1.2).
    - [range_decision]: the server's answer to a GET with Range once the
      preconditions said to honor it: 200 (the field is ignored: other
      method, unknown unit, invalid specifier, empty representation),
      206 with the satisfiable ranges in the order requested, or 416.
    - [content_range]: "bytes first-last/complete-length" and
      "bytes */complete-length"; [parse_content_range] reads it back
      ([content_range_roundtrip]).
    - [partial_body]: the bytes of one part; [partial_body_exact]: it is
      exactly the selected range of the representation. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional.
Import ListNotations.

(** ** Ranges-specifier *)

Inductive rspec := SInt (first : nat) (last : option nat) | SSuffix (n : nat).

Fixpoint read_digits (u : bytes) : bytes * bytes :=
  match u with
  | b :: r => match dig b with Some _ => let '(d, r') := read_digits r in (b :: d, r') | None => ([], u) end
  | [] => ([], [])
  end.

Definition read_pos (u : bytes) : option (nat * bytes) :=
  match read_digits u with ([], _) => None | (d, r) => Some (decimal_value d, r) end.

Definition parse_spec (u : bytes) : option rspec :=
  match u with
  | b :: r =>
      if byte_eqb b x2d then
        match read_pos r with Some (n, []) => Some (SSuffix n) | _ => None end
      else
        match read_pos u with
        | Some (a, b2 :: r2) =>
            if byte_eqb b2 x2d then
              match r2 with
              | [] => Some (SInt a None)
              | _ => match read_pos r2 with Some (z, []) => if a <=? z then Some (SInt a (Some z)) else None | _ => None end
              end
            else None
        | _ => None
        end
  | [] => None
  end.

Definition s_bytes : bytes := [x62; x79; x74; x65; x73].

(** A range-set is a non-empty list; empty list elements are allowed
    (§5.6.1.2) and skipped. *)
Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some a :: l' => option_map (cons a) (all_some l')
  | None :: _ => None
  end.

Inductive ranges := RBytes (l : list rspec) | ROther | RInvalid.

Definition parse_ranges (u : bytes) : ranges :=
  match split_first x3d u with
  | Some (unit, set) =>
      if negb (matchb token unit) then RInvalid
      else if negb (bytes_eqb (lower unit) s_bytes) then ROther
      else
        match all_some (map parse_spec (list_elems [set])) with
        | Some ((_ :: _) as l) => RBytes l
        | _ => RInvalid
        end
  | None => RInvalid
  end.

(** ** Satisfiable ranges (§14.1.2) *)

Definition resolve (len : nat) (s : rspec) : option (nat * nat) :=
  match s with
  | SInt a None => if a <? len then Some (a, len - 1) else None
  | SInt a (Some z) => if (a <? len) && (a <=? z) then Some (a, Nat.min z (len - 1)) else None
  | SSuffix n => if (0 <? n) && (0 <? len) then Some (len - Nat.min n len, len - 1) else None
  end.

Lemma resolve_in len s a z : resolve len s = Some (a, z) -> a <= z < len.
Proof.
  destruct s as [a0 [z0|]|n]; simpl.
  - destruct ((a0 <? len) && (a0 <=? z0)) eqn:E; [|discriminate]. intros H. injection H as <- <-.
    apply andb_true_iff in E as [E F]. apply Nat.ltb_lt in E. apply Nat.leb_le in F. lia.
  - destruct (a0 <? len) eqn:E; [|discriminate]. intros H. injection H as <- <-. apply Nat.ltb_lt in E. lia.
  - destruct ((0 <? n) && (0 <? len)) eqn:E; [|discriminate]. intros H. injection H as <- <-.
    apply andb_true_iff in E as [E1 E2]. apply Nat.ltb_lt in E1, E2. lia.
Qed.

Lemma resolve_int_le len a z a' z' : resolve len (SInt a (Some z)) = Some (a', z') -> z' <= z.
Proof. simpl. destruct ((a <? len) && (a <=? z)); [|discriminate]. intros H. injection H as <- <-. lia. Qed.

Fixpoint satisfiable (len : nat) (l : list rspec) : list (nat * nat) :=
  match l with
  | [] => []
  | s :: l' => match resolve len s with Some r => r :: satisfiable len l' | None => satisfiable len l' end
  end.

(** ** The decision *)

Inductive rdecision := RFull | RPartial (rs : list (nat * nat)) | RUnsatisfiable.

(** [honor]: the preconditions (If-Range) allow the range (from
    [Conditional.eval_pre]); [supports]: the server supports ranges for
    the resource. *)
Definition range_decision (supports honor : bool) (m : bytes) (range_vals : list bytes) (len : nat)
  : rdecision :=
  if negb (supports && honor && bytes_eqb m s_GET) then RFull
  else
    match range_vals with
    | [v] =>
        match parse_ranges v with
        | RBytes l =>
            if len =? 0 then RFull
            else match satisfiable len l with [] => RUnsatisfiable | rs => RPartial rs end
        | _ => RFull
        end
    | _ => RFull
    end.

Theorem range_ignored_unless_get supports honor m vals len :
  bytes_eqb m s_GET = false -> range_decision supports honor m vals len = RFull.
Proof. intros H. unfold range_decision. rewrite H, andb_false_r. reflexivity. Qed.

Theorem range_unknown_unit_ignored supports honor m v len :
  parse_ranges v = ROther -> range_decision supports honor m [v] len = RFull.
Proof. intros H. unfold range_decision. destruct (negb _); [reflexivity|]. rewrite H. reflexivity. Qed.

Theorem partial_ranges_in_bounds supports honor m vals len rs a z :
  range_decision supports honor m vals len = RPartial rs -> In (a, z) rs -> a <= z < len.
Proof.
  unfold range_decision. destruct (negb _); [discriminate|].
  destruct vals as [|v [|]]; try discriminate. destruct (parse_ranges v) as [l| |]; try discriminate.
  destruct (len =? 0); [discriminate|].
  intros H. assert (Hs : satisfiable len l = rs) by (destruct (satisfiable len l); [discriminate|injection H; auto]).
  subst rs. clear H. induction l as [|s l IH]; [contradiction|]. simpl.
  destruct (resolve len s) as [[a' z']|] eqn:E; [|exact IH].
  intros [H|H]; [injection H as -> ->; exact (resolve_in _ _ _ _ E)|exact (IH H)].
Qed.

(** 416 only when no range is satisfiable. *)
Theorem unsatisfiable_iff supports honor m v len l :
  supports && honor && bytes_eqb m s_GET = true -> parse_ranges v = RBytes l -> len <> 0 ->
  (range_decision supports honor m [v] len = RUnsatisfiable <-> forall s, In s l -> resolve len s = None).
Proof.
  intros Hg Hp Hl. unfold range_decision. rewrite Hg. simpl. rewrite Hp.
  destruct (len =? 0) eqn:E; [apply Nat.eqb_eq in E; contradiction|].
  assert (K : satisfiable len l = [] <-> forall s, In s l -> resolve len s = None).
  { clear Hp. induction l as [|s l IH]; simpl; [split; [intros _ s []|reflexivity]|].
    destruct (resolve len s) eqn:R; split.
    - discriminate.
    - intros H. rewrite (H s (or_introl eq_refl)) in R. discriminate.
    - intros H s' [<-|Hin]; [exact R|exact (proj1 IH H s' Hin)].
    - intros H. apply (proj2 IH). intros s' Hin. apply H. right. exact Hin. }
  destruct (satisfiable len l) eqn:S; split; intros H.
  - apply K. reflexivity.
  - reflexivity.
  - discriminate H.
  - apply K in H. discriminate H.
Qed.

(** The ranges are served in the order they were requested (§15.3.7.2),
    unsatisfiable ones left out. *)
Theorem partial_order supports honor m v len l rs :
  range_decision supports honor m [v] len = RPartial rs -> parse_ranges v = RBytes l ->
  rs = satisfiable len l.
Proof.
  intros H Hp. unfold range_decision in H. destruct (negb _); [discriminate|]. rewrite Hp in H.
  destruct (len =? 0); [discriminate|]. destruct (satisfiable len l); [discriminate|]. injection H; auto.
Qed.

(** ** The parts *)

Definition partial_body (rep : bytes) (r : nat * nat) : bytes :=
  firstn (S (snd r) - fst r) (skipn (fst r) rep).

Theorem partial_body_exact rep a z : a <= z < length rep ->
  length (partial_body rep (a, z)) = S z - a /\
  firstn a rep ++ partial_body rep (a, z) ++ skipn (S z) rep = rep.
Proof.
  intros H. unfold partial_body. cbn [fst snd]. split.
  - rewrite length_firstn, length_skipn. lia.
  - replace (skipn (S z) rep) with (skipn (S z - a) (skipn a rep))
      by (rewrite skipn_skipn; f_equal; lia).
    rewrite firstn_skipn. apply firstn_skipn.
Qed.

(** ** Content-Range (§14.4) *)

(** [CRSatU a z]: "bytes a-z/*", complete length unknown (§14.4). *)
Inductive crange := CRSat (first last complete : nat) | CRUnsat (complete : nat) | CRSatU (first last : nat).

Definition content_range (c : crange) : bytes :=
  match c with
  | CRSat a z len => s_bytes ++ SP :: dec a ++ x2d :: dec z ++ x2f :: dec len
  | CRUnsat len => s_bytes ++ SP :: x2a :: x2f :: dec len
  | CRSatU a z => s_bytes ++ SP :: dec a ++ x2d :: dec z ++ [x2f; x2a]
  end.

(** §14.4: a range-resp with last-pos below first-pos, or a complete-length
    not above last-pos, is invalid. *)
Definition crange_valid (c : crange) : Prop :=
  match c with CRSat a z len => a <= z < len | CRUnsat _ => True | CRSatU a z => a <= z end.

Definition parse_cr_body (r : bytes) : option crange :=
  match r with
  | [] => None
  | b :: r0 =>
      if byte_eqb b x2a then
        match r0 with x :: r' => if byte_eqb x x2f then
                       match read_pos r' with Some (len, []) => Some (CRUnsat len) | _ => None end
                     else None
                | [] => None end
      else
        match read_pos r with
        | Some (a, x :: r1) =>
            if byte_eqb x x2d then
              match read_pos r1 with
              | Some (z, y :: r2) =>
                  if byte_eqb y x2f && (a <=? z) then
                    match read_pos r2 with
                    | Some (len, []) => if z <? len then Some (CRSat a z len) else None
                    | _ => match r2 with [s] => if byte_eqb s x2a then Some (CRSatU a z) else None | _ => None end
                    end
                  else None
              | _ => None
              end
            else None
        | _ => None
        end
  end.

(** The range unit is a token compared case-insensitively (§14.1). *)
Definition parse_content_range (u : bytes) : option crange :=
  if bytes_eqb (lower (firstn 6 u)) (s_bytes ++ [SP]) then parse_cr_body (skipn 6 u) else None.

Theorem parse_content_range_valid u c : parse_content_range u = Some c -> crange_valid c.
Proof.
  unfold parse_content_range. destruct (bytes_eqb _ _); [|discriminate]. unfold parse_cr_body.
  destruct (skipn 6 u) as [|b r0]; [discriminate|].
  destruct (byte_eqb b x2a).
  - destruct r0 as [|x r']; [discriminate|]. destruct (byte_eqb x x2f); [|discriminate].
    destruct (read_pos r') as [[len []]|]; try discriminate. intros H; injection H as <-. exact I.
  - destruct (read_pos (b :: r0)) as [[a [|x r1]]|]; try discriminate.
    destruct (byte_eqb x x2d); [|discriminate].
    destruct (read_pos r1) as [[z [|y r2]]|]; try discriminate.
    destruct (byte_eqb y x2f && (a <=? z)) eqn:E; [|discriminate]. apply andb_true_iff in E as [_ E].
    apply Nat.leb_le in E.
    destruct (read_pos r2) as [[len [|w ws]]|].
    + destruct (z <? len) eqn:L; [|discriminate]. apply Nat.ltb_lt in L. intros H; injection H as <-. simpl. lia.
    + destruct r2 as [|s [|]]; try discriminate. destruct (byte_eqb s x2a); [|discriminate].
      intros H; injection H as <-. exact E.
    + destruct r2 as [|s [|]]; try discriminate. destruct (byte_eqb s x2a); [|discriminate].
      intros H; injection H as <-. exact E.
Qed.

Lemma dig_DIGIT b : matches DIGIT [b] -> exists d, dig b = Some d.
Proof.
  intros H. inversion H as [|lo hi c H2| | | | |]; subst. unfold dig. cbn in H2.
  replace ((48 <=? bnat b) && (bnat b <=? 57)) with true; [eexists; reflexivity|].
  symmetry. apply andb_true_iff. split; apply Nat.leb_le; lia.
Qed.

Lemma read_digits_stop d b r : Forall (fun c => matches DIGIT [c]) d -> dig b = None ->
  read_digits (d ++ b :: r) = (d, b :: r).
Proof.
  induction 1 as [|c d Hc _ IH]; intros Hb; simpl; [rewrite Hb; reflexivity|].
  destruct (dig_DIGIT c Hc) as [k ->]. rewrite IH by exact Hb. reflexivity.
Qed.

Lemma read_digits_end d : Forall (fun c => matches DIGIT [c]) d -> read_digits d = (d, []).
Proof.
  induction 1 as [|c d Hc _ IH]; simpl; [reflexivity|].
  destruct (dig_DIGIT c Hc) as [k ->]. rewrite IH. reflexivity.
Qed.

Lemma dec_digits n : Forall (fun c => matches DIGIT [c]) (dec n) /\ dec n <> [] /\ decimal_value (dec n) = n.
Proof.
  destruct (dec_ok n) as [H V]. destruct (plus_charclass DIGIT _ eq_refl H) as [Hne F].
  split; [|split; assumption]. eapply Forall_impl; [|exact F]. intros c Hc. apply matchb_spec. exact Hc.
Qed.

Lemma read_pos_stop n b r : dig b = None -> read_pos (dec n ++ b :: r) = Some (n, b :: r).
Proof.
  intros Hb. destruct (dec_digits n) as (F & Hne & V). unfold read_pos. rewrite read_digits_stop by assumption.
  destruct (dec n) as [|c d] eqn:E; [contradiction|]. cbv beta iota. rewrite V. reflexivity.
Qed.

Lemma read_pos_end n : read_pos (dec n) = Some (n, []).
Proof.
  destruct (dec_digits n) as (F & Hne & V). unfold read_pos. rewrite read_digits_end by assumption.
  destruct (dec n) as [|c d] eqn:E; [contradiction|]. cbv beta iota. rewrite V. reflexivity.
Qed.

Lemma cr_prefix w : parse_content_range ((s_bytes ++ [SP]) ++ w) = parse_cr_body w.
Proof. unfold parse_content_range. reflexivity. Qed.

Lemma dec_head n w : exists b r, dec n ++ w = b :: r /\ byte_eqb b x2a = false.
Proof.
  destruct (dec_digits n) as (Fa & Na & Va). destruct (dec n) as [|c d] eqn:Ea; [contradiction|].
  exists c, (d ++ w). split; [reflexivity|].
  inversion Fa as [|? ? H0 _]. destruct (byte_eqb c x2a) eqn:Ec; [|reflexivity].
  apply byte_eqb_eq in Ec. subst c. inversion H0; subst; match goal with Hr : _ <= _ <= _ |- _ => vm_compute in Hr; lia end.
Qed.

Theorem content_range_roundtrip c : crange_valid c -> parse_content_range (content_range c) = Some c.
Proof.
  intros Hv. destruct c as [a z len|len|a z]; unfold content_range.
  - change (s_bytes ++ SP :: dec a ++ x2d :: dec z ++ x2f :: dec len)
      with ((s_bytes ++ [SP]) ++ dec a ++ x2d :: dec z ++ x2f :: dec len).
    rewrite cr_prefix. destruct (dec_head a (x2d :: dec z ++ x2f :: dec len)) as (b & r & Edw & Hb).
    unfold parse_cr_body. rewrite Edw, Hb, <- Edw.
    rewrite (read_pos_stop a x2d) by reflexivity. cbn -[read_pos dec].
    rewrite (read_pos_stop z x2f) by reflexivity. cbn -[read_pos dec].
    destruct Hv as [H1 H2]. apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. rewrite H1. cbn -[read_pos dec].
    rewrite read_pos_end. change (match len with 0 => false | S m' => z <=? m' end) with (z <? len). rewrite H2. reflexivity.
  - change (s_bytes ++ SP :: x2a :: x2f :: dec len) with ((s_bytes ++ [SP]) ++ x2a :: x2f :: dec len).
    rewrite cr_prefix. cbn -[read_pos dec]. rewrite read_pos_end. reflexivity.
  - change (s_bytes ++ SP :: dec a ++ x2d :: dec z ++ [x2f; x2a])
      with ((s_bytes ++ [SP]) ++ dec a ++ x2d :: dec z ++ [x2f; x2a]).
    rewrite cr_prefix. destruct (dec_head a (x2d :: dec z ++ [x2f; x2a])) as (b & r & Edw & Hb).
    unfold parse_cr_body. rewrite Edw, Hb, <- Edw.
    rewrite (read_pos_stop a x2d) by reflexivity. cbn -[read_pos dec].
    rewrite (read_pos_stop z x2f) by reflexivity. cbn -[read_pos dec].
    apply Nat.leb_le in Hv. rewrite Hv. reflexivity.
Qed.
