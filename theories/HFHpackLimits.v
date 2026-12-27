(** RFC 7541 §§7.1–7.4. A mathematical decoder can read without
    implementation bounds. A deployed receiver declares finite limits.
    In particular name and value lengths count *encoded* bytes. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFHpackTable HFHpack.
Import ListNotations.

Definition finite (l : limits) :=
  exists n k, value_limit l = Some n /\ byte_limit l = Some k.
Definition bounded p :=
  finite (index_bound p) /\ finite (name_bound p) /\
  finite (value_bound p) /\ finite (size_bound p).
Definition accepts p c x r := bounded p /\ receive p c x = Some r.

Theorem mathematical_only : ~bounded arbitrary.
Proof. intros [[n [k [E _]]] _]. discriminate. Qed.

Theorem accepted_integer n k w x v y :
  integer (Bound (Some n) (Some k)) w x = Some (v,y) ->
  (v <= n)%N /\ length x - length y <= k.
Proof.
  intros E. apply limits_only in E as [_ B]. apply andb_true_iff in B as [V L].
  split; [now apply N.leb_le|now apply Nat.leb_le].
Qed.
Theorem accepted_literal n k w x v y :
  literal (Bound (Some n) (Some k)) w x = Some (v,y) ->
  exists len z, integer (Bound (Some n) (Some k)) w x = Some (len,z) /\
    (len <= n)%N /\ length x - length z <= k /\
    length z = N.to_nat len + length y.
Proof.
  destruct x as [|h t]; [discriminate|]. unfold literal.
  destruct (integer _ _ _) as [[len z]|] eqn:E; [|discriminate].
  destruct (N.leb _ _) eqn:L; [|discriminate].
  destruct (if flag _ _ then _ else _); [|discriminate].
  intros H. injection H as _ <-. exists len,z.
  pose proof (accepted_integer _ _ _ _ _ _ E) as [V K].
  split; [reflexivity|]. split; [exact V|]. split; [exact K|].
  rewrite length_skipn. apply N.leb_le in L. lia.
Qed.

Lemma overhead rows : (32 * N.of_nat (length rows) <= used rows)%N.
Proof.
  induction rows as [|h t IH]; [reflexivity|].
  cbn [length used]. rewrite Nat2N.inj_succ. unfold cost. lia.
Qed.
Theorem state_bound p c x r : fits (current c) -> accepts p c x r ->
  (32 * N.of_nat (length (entries (final r))) <= capacity (final r))%N.
Proof.
  intros F [_ H]. eapply N.le_trans; [apply overhead|].
  exact (received_fits _ _ _ _ F H).
Qed.

(** Optional encoder policy. A logical trust domain at the encoder
    can restrict references without altering the decoder's index space.
    [owners] labels prior dynamic entries newest first. *)
Section Domains.
Context {domain : Type}.
Variable shared : domain -> domain -> Prop.
Definition may_use (owners : list domain) who i :=
  (1 <= i <= 61)%N \/
  ((62 <= i)%N /\ exists d, nth_error owners (N.to_nat (i-62)) = Some d /\ shared who d).
Theorem static_public owners who i :
  (1 <= i <= 61)%N -> may_use owners who i.
Proof. now left. Qed.
Theorem unshared owners who d i :
  (62 <= i)%N -> nth_error owners (N.to_nat (i-62)) = Some d ->
  ~ shared who d -> ~ may_use owners who i.
Proof. intros L E H [K|[_ [x [X S]]]]; [lia|congruence]. Qed.
End Domains.

Definition conceal (sensitive : field -> Prop) r :=
  Forall (fun x => sensitive (fst x) -> snd x = Never) (fields r).
Theorem sensitive_literal sensitive r f rep : conceal sensitive r ->
  In (f,rep) (fields r) -> sensitive f -> rep = Never.
Proof.
  unfold conceal. rewrite Forall_forall. intros P I F. exact (P _ I F).
Qed.
