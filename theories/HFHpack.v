(** RFC 7541 §§2–6. One direction of a connection. A decoded occurrence
    retains its representation even when its value duplicates another. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HpackTables HFHpackWire HFHpackTable HFH2Frames.
Import ListNotations.

Record policy := Policy {
  index_bound : limits; name_bound : limits; value_bound : limits; size_bound : limits
}.
Definition arbitrary := Policy unlimited unlimited unlimited unlimited.

Inductive form := Indexed | Incremental | Without | Never.
Definition marked := (field * form)%type.
Definition name p t width x :=
  match integer (index_bound p) width x with
  | Some (N0,y) => literal (name_bound p) 7 y
  | Some (i,y) => option_map (fun f => (fst f,y)) (lookup t i)
  | None => None
  end.

Definition read_field p t h tail : option (marked * bytes) :=
  let x := h :: tail in
  if flag h 7 then
    match integer (index_bound p) 7 x with
    | Some (i,y) => option_map (fun f => ((f,Indexed),y)) (lookup t i)
    | None => None end
  else
    let inc := flag h 6 in
    match name p t (if inc then 6 else 4) x with
    | Some (k,y) =>
        option_map (fun v => (((k,fst v),if inc then Incremental
                   else if flag h 4 then Never else Without),snd v))
                   (literal (value_bound p) 7 y)
    | None => None end.

Definition apply_field (f : marked) t :=
  match snd f with Incremental => insert (fst f) t | _ => t end.
Definition update h := negb (flag h 7) && negb (flag h 6) && flag h 5.
Record output := Done { final : table; changes : list N; fields : list marked }.
Definition prepend_size n r := Done (final r) (n :: changes r) (fields r).
Definition prepend_field f r := Done (final r) (changes r) (f :: fields r).

Fixpoint parse fuel p maximum start t (x : bytes) : option output :=
  match x,fuel with
  | [],_ => Some (Done t [] [])
  | _,0 => None
  | h::tail,S n =>
    if update h then
      if start : bool then
        match integer (size_bound p) 5 x with
        | Some (k,y) =>
            if N.leb k maximum then
              option_map (prepend_size k) (parse n p maximum true (resize k t) y)
            else None
        | None => None end
      else None
    else
      match read_field p t h tail with
      | Some (f,y) =>
          option_map (prepend_field f) (parse n p maximum false (apply_field f t) y)
      | None => None end
  end.

Lemma name_progress p t w x k y : name p t w x = Some (k,y) -> length y < length x.
Proof.
  unfold name. destruct (integer _ _ _) as [[i z]|] eqn:E; [|discriminate].
  apply consumed in E. destruct i.
  - intros H. apply literal_shorter in H. lia.
  - destruct (lookup _ _); [|discriminate]. intros H. injection H as _ <-. exact E.
Qed.

Lemma field_progress p t h tail f y :
  read_field p t h tail = Some (f,y) -> length y < length (h::tail).
Proof.
  unfold read_field. destruct (flag h 7).
  - destruct (integer _ _ _) as [[i z]|] eqn:E; [|discriminate].
    destruct (lookup _ _); [|discriminate]. intros H. injection H as _ <-. eapply consumed; eauto.
  - destruct (name _ _ _ _) as [[k z]|] eqn:E; [|discriminate].
    destruct (literal _ _ _) as [[v r]|] eqn:L; [|discriminate].
    intros H. injection H as _ <-. apply name_progress in E. apply literal_shorter in L. lia.
Qed.

Theorem enough p m n : forall t x b, length x <= n ->
  parse n p m b t x = parse (S n) p m b t x.
Proof.
  induction n as [|n IH]; intros t [|h xs] b L; try reflexivity.
  - cbn in L. lia.
  - unfold parse at 1; fold parse. change (S (length xs) <= S n) in L.
    destruct (update h) eqn:U.
    + destruct b; [|cbn [parse]; rewrite U; reflexivity].
      destruct (integer _ _ _) as [[i z]|] eqn:E.
      * pose proof (consumed _ _ _ _ _ E) as A. cbn [length] in A.
        rewrite (IH _ z _ ltac:(lia)). unfold parse at 2; fold parse. rewrite U,E. reflexivity.
      * unfold parse; fold parse. rewrite U,E. reflexivity.
    + destruct (read_field _ _ _ _) as [[f z]|] eqn:E.
      * pose proof (field_progress _ _ _ _ _ _ E) as A. cbn [length] in A.
        rewrite (IH _ z _ ltac:(lia)). unfold parse at 2; fold parse. rewrite U,E. reflexivity.
      * unfold parse; fold parse. rewrite U,E. reflexivity.
Qed.

Theorem preserves_space p m n : forall t x b out, fits t ->
  parse n p m b t x = Some out -> fits (final out).
Proof.
  induction n as [|n IH]; intros t [|h xs] b out F; cbn [parse]; try discriminate;
    try (intros H; injection H as <-; exact F).
  destruct (update h).
  - destruct b; [|discriminate]. destruct (integer _ _ _) as [[k y]|]; [|discriminate].
    destruct (N.leb _ _); [|discriminate].
    destruct (parse _ _ _ _ _ _) eqn:E; [|discriminate].
    intros H. injection H as <-. cbn [final prepend_size]. eapply IH; [|exact E]. apply resize_fits.
  - destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate].
    destruct (parse _ _ _ _ _ _) eqn:E; [|discriminate].
    intros H. injection H as <-. cbn [final prepend_field].
    eapply IH; [|exact E]. unfold apply_field. destruct (snd f); auto using insert_fits.
Qed.

(** Low tracks all intervening acknowledged reductions, including when
    the latest ceiling has recovered before a block arrives. *)
Record context := Context { current : table; ceiling : N; low : N }.
Definition initial := Context empty 4096 4096.
Definition acknowledge c k := Context (current c) k (N.min (low c) k).
Definition obeys c ns :=
  if N.ltb (low c) (capacity (current c)) then
    match ns with [] => false | n::_ => N.leb n (low c) end
  else true.
Definition receive p c x :=
  match parse (length x) p (ceiling c) true (current c) x with
  | Some r => if obeys c (changes r) then Some r else None
  | None => None
  end.
Definition next c r := Context (final r) (ceiling c) (ceiling c).
Definition plain r := map fst (fields r).
Definition decode p c x := option_map (fun r => (next c r, plain r)) (receive p c x).

Theorem received_fits p c x r :
  fits (current c) -> receive p c x = Some r -> fits (current (next c r)).
Proof.
  unfold receive. destruct (parse _ _ _ _ _ _) eqn:E; [|discriminate].
  destruct (obeys _ _); [|discriminate]. intros F H. injection H as <-.
  eapply preserves_space; eauto.
Qed.
Theorem required_shrink p c x r :
  (low c < capacity (current c))%N -> receive p c x = Some r ->
  exists k tail, changes r = k::tail /\ (k <= low c)%N.
Proof.
  intros H. unfold receive,obeys. rewrite (proj2 (N.ltb_lt _ _) H).
  destruct (parse _ _ _ _ _ _) as [a|]; [|discriminate].
  destruct (changes a) eqn:E; [discriminate|].
  destruct (N.leb _ _) eqn:L; [|discriminate].
  intros F. injection F as <-. eexists _,_. split; [exact E|now apply N.leb_le].
Qed.
Theorem connection_fault p c x i op :
  receive p c x = None ->
  HFH2Frames.block (decode p) c i op true x = HFH2Frames.ConnectionError HFH2Frames.CompressionError.
Proof. intros H. apply HFH2Frames.decompression_required. unfold decode. rewrite H. reflexivity. Qed.

(** A sender may choose any decodable representation, including
    non-minimal integers within implementation bounds. History contains
    selected capacities with their respective peer maxima at selection. *)
Definition encode c (history : list (N*N)) fs x r :=
  Forall (fun kv => (fst kv <= snd kv)%N) history /\
  receive arbitrary c x = Some r /\ scheduled (ceiling c) (map fst history) (changes r) /\
  plain r = fs.
Theorem in_order c history fs x r :
  encode c history fs x r -> decode arbitrary c x = Some (next c r,fs).
Proof. intros [_ [E [_ <-]]]. unfold decode. rewrite E. reflexivity. Qed.

Inductive destination := Hpack (rep : form) | OtherCodec (indexes_value : bool).
Definition forward (f : marked) out :=
  snd f = Never ->
  match out with Hpack rep => rep = Never | OtherCodec i => i = false end.
Theorem keep_never f rep : forward (f,Never) (Hpack rep) -> rep = Never.
Proof. intros H. exact (H eq_refl). Qed.
Theorem prohibit_index f : ~forward (f,Never) (OtherCodec true).
Proof. intros H. discriminate (H eq_refl). Qed.

Theorem over_ceiling n p c h xs k y :
  update h = true -> integer (size_bound p) 5 (h :: xs) = Some (k,y) ->
  (ceiling c < k)%N ->
  parse (S n) p (ceiling c) true (current c) (h::xs) = None.
Proof.
  intros U E L. cbn [parse]. rewrite U,E,(proj2 (N.leb_gt _ _) L). reflexivity.
Qed.
Theorem late_change n p m t h xs :
  update h = true -> parse (S n) p m false t (h::xs) = None.
Proof. intros U. cbn [parse]. now rewrite U. Qed.

(** Occurrence mapping is supplied by the forwarding transformation.
    Removed fields have no outgoing occurrence. *)
Definition reencode r s (copies : nat -> nat -> Prop) :=
  forall i j a b, copies i j -> nth_error (fields r) i = Some a ->
    nth_error (fields s) j = Some b -> forward a (Hpack (snd b)).
Theorem retained r s copies i j f b :
  reencode r s copies -> copies i j ->
  nth_error (fields r) i = Some (f,Never) -> nth_error (fields s) j = Some b ->
  snd b = Never.
Proof. intros H C I J. exact (H i j _ _ C I J eq_refl). Qed.
