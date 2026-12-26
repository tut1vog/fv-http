(** RFC 7541. Connection directions, first-block updates and the
    propagation of Never through a sequence of HPACK hops. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HpackTables HFHpackWire HFHpackTable
  HFHpack HFHpackLimits HFH2Control HFH2ControlSync HFH2Compression
  HFHpackReplay HFHpackEx.
Import ListNotations.
Local Open Scope N_scope.

(** A direction designates compressed traffic, not the direction of
    transmission of a SETTINGS frame. No per-stream compression state. *)
Inductive direction := Request | Response.
Definition opposite d := match d with Request => Response | Response => Request end.
Definition duplex := direction -> context.
Definition start : duplex := fun _ => HFHpack.initial.
Definition store (s : duplex) d c : duplex :=
  fun i => match d,i with
  | Request,Request | Response,Response => c
  | _,_ => s i
  end.
Inductive action := Limit (k : N) | Block (x : bytes).
Definition run p a c :=
  match a with
  | Limit k => Some (acknowledge c k)
  | Block x => option_map (next c) (receive p c x)
  end.
Definition step p (s : duplex) d a :=
  option_map (store s d) (run p a (s d)).

Theorem initially_empty d : entries (current (start d)) = [].
Proof. reflexivity. Qed.

Theorem independent p s d a t : step p s d a = Some t ->
  run p a (s d) = Some (t d) /\ t (opposite d) = s (opposite d).
Proof.
  unfold step. destruct (run _ _ _) as [c|]; [|discriminate].
  intros E. injection E as <-. destruct d; split; reflexivity.
Qed.

(** Both the table and the protocol bounds remain unchanged under any
    number of successful actions in the reverse direction. *)
Inductive sequence p d : duplex -> list action -> duplex -> Prop :=
| stop s : sequence p d s [] s
| more s a t xs u : step p s d a = Some t ->
    sequence p d t xs u -> sequence p d s (a::xs) u.

Theorem reverse_unchanged p d s xs t :
  sequence p d s xs t -> t (opposite d) = s (opposite d).
Proof.
  induction 1 as [|s a t xs u E _ IH]; [reflexivity|].
  rewrite IH. exact (proj2 (independent _ _ _ _ _ E)).
Qed.

(** A first change is witnessed by actual bytes, including the integer
    prefix and the bound in force at this block. *)
Definition starts_with p c x k :=
  exists h tail rest,
    x = h::tail /\ update h = true /\
    integer (size_bound p) 5 x = Some (k,rest) /\ k <= ceiling c.

Lemma first_change p c x r k ks :
  receive p c x = Some r -> changes r = k::ks -> starts_with p c x k.
Proof.
  unfold receive. destruct (parse _ _ _ _ _ _) as [o|] eqn:E; [|discriminate].
  destruct (obeys _ _); [|discriminate]. intros H. injection H as <-.
  destruct x as [|h tail]; cbn [parse length] in E.
  - injection E as <-. discriminate.
  - destruct (update h) eqn:U.
    + destruct (integer _ _ _) as [[n rest]|] eqn:I; [|discriminate].
      destruct (n <=? ceiling c) eqn:B; [|discriminate].
      destruct (parse _ _ _ _ _ _) as [z|]; [|discriminate].
      injection E as <-. cbn [changes prepend_size]. intros L. injection L as <- _.
      exists h,tail,rest. repeat split; auto. now apply N.leb_le.
    + destruct (read_field _ _ _ _) as [[f rest]|]; [|discriminate].
      destruct (parse _ _ _ _ _ _) as [z|] eqn:P; [|discriminate].
      injection E as <-. cbn [changes prepend_field].
      rewrite (proj1 (parse_replay _ _ _ _ _ _ _ P) eq_refl). discriminate.
Qed.

Theorem first_after_confirmation who s t writes p x r :
  progress who (control s) (Incoming Ack) writes t ->
  limit (confirmed t) < capacity (current (decoder s)) ->
  accepts p (advance (Incoming Ack) t (decoder s)) x r ->
  exists k, starts_with p (advance (Incoming Ack) t (decoder s)) x k /\
    k <= limit (confirmed t).
Proof.
  intros P L A.
  destruct (first_after_ack _ _ _ _ _ _ _ P L A) as [k [ks [C B]]].
  exists k. split; [eapply first_change; [exact (proj2 A)|exact C]|exact B].
Qed.

Theorem sent_within_limit c log fs x r k :
  encode c log fs x r -> In k (changes r) -> k <= ceiling c.
Proof.
  intros [_ [_ [[B _] _]]]. rewrite Forall_forall in B. apply B.
Qed.

Theorem changed_before_block c a log fs x r :
  encode c (a::log) fs x r ->
  starts_with arbitrary c x (fold_left N.min (map fst log) (fst a)).
Proof.
  intros [_ [R [[_ S] _]]]. cbn [map] in S.
  remember (fold_left N.min (map fst log) (fst a)) as k.
  assert (L : exists tail, changes r = k::tail).
  { destruct S as [S|[i [j [xs [E S]]]]].
    - cbn [signals] in S. rewrite <- Heqk in S.
      destruct (k =? last (map fst log) (fst a)) eqn:B.
      + apply N.eqb_eq in B. rewrite <- B in S. eauto.
      + eauto.
    - injection E as <- T. rewrite S, Heqk, T. eauto. }
  destruct L as [tail L]. exact (first_change _ _ _ _ _ _ R L).
Qed.

(** A full-list relay keeps every occurrence in order. In particular a
    missing correspondence cannot discharge its forwarding obligation. *)
Definition relay c log source x dest :=
  encode c log (plain source) x dest /\ reencode source dest eq.

Theorem relay_never c log source x dest i f :
  relay c log source x dest ->
  nth_error (fields source) i = Some (f,Never) ->
  nth_error (fields dest) i = Some (f,Never).
Proof.
  intros [[_ [_ [_ E]]] R] A. unfold plain in E.
  pose proof (f_equal (fun xs => nth_error xs i) E) as H.
  cbn beta in H. rewrite !nth_error_map in H. unfold marked in *. rewrite A in H.
  destruct (@nth_error (field * form) (fields dest) i) as [[g rep]|] eqn:B; [|discriminate].
  pose proof (retained _ _ _ _ _ _ _ R eq_refl A B) as K.
  cbn [snd] in K. injection H as ->. now rewrite K.
Qed.

Inductive hops : output -> output -> Prop :=
| origin r : hops r r
| via r s c log x t : hops r s -> relay c log s x t -> hops r t.

Theorem protected_path sensitive r t i f rep :
  conceal sensitive r -> sensitive f ->
  nth_error (fields r) i = Some (f,rep) ->
  hops r t -> nth_error (fields t) i = Some (f,Never).
Proof.
  intros C S E H.
  pose proof (sensitive_literal _ _ _ _ C (nth_error_In _ _ E) S) as N.
  subst rep. induction H as [|r s c log x t _ IH R].
  - exact E.
  - eapply relay_never; [exact R|]. apply IH; assumption.
Qed.

Theorem no_index_on_hpack f rep :
  forward (f,Never) (Hpack rep) -> rep <> Indexed /\ rep <> Incremental.
Proof. intros H. rewrite (keep_never _ _ H). split; discriminate. Qed.

(** The first four bits 0001 identify a literal whose name can still
    be indexed. Only its value is required to be literal. *)
Theorem never_wire n p m t h tail k y v rest r :
  flag h 7 = false -> flag h 6 = false -> flag h 5 = false -> flag h 4 = true ->
  name p t 4 (h::tail) = Some (k,y) ->
  literal (value_bound p) 7 y = Some (v,rest) ->
  parse n p m false t rest = Some r ->
  parse (S n) p m true t (h::tail) = Some (prepend_field ((k,v),Never) r).
Proof.
  intros A B C D K V P. cbn [parse]. unfold update, read_field.
  rewrite A,B,C,D. cbn [negb andb]. rewrite K,V. cbn [fst snd apply_field option_map].
  now rewrite P.
Qed.

(** Resolve a dynamic name in the old table even if insertion evicts it. *)
Theorem incremental_wire n p m t h tail i y k old v rest r :
  flag h 7 = false -> flag h 6 = true ->
  integer (index_bound p) 6 (h::tail) = Some (Npos i,y) ->
  lookup t (Npos i) = Some (k,old) ->
  literal (value_bound p) 7 y = Some (v,rest) ->
  parse n p m false (insert (k,v) t) rest = Some r ->
  parse (S n) p m true t (h::tail) = Some (prepend_field ((k,v),Incremental) r).
Proof.
  intros A B I K V P. cbn [parse]. unfold update, read_field.
  rewrite A,B. cbn [negb andb]. unfold name. rewrite I,K.
  cbn [option_map fst]. rewrite V. cbn [fst snd apply_field option_map].
  exact (f_equal (option_map (prepend_field ((k,v),Incremental))) P).
Qed.

(** An actual table-size change in the interval forces a wire update,
    even if a subsequent selection restores the old size. *)
Lemma unchanged c es d t :
  choices c es d t [] ->
  capacity t = capacity (current c) /\
  Forall (fun e => selected e = capacity (current c)) es.
Proof.
  intros C. remember (@nil (N*N)) as l.
  induction C as [|es d u l e d' k H IH A B K]; [split; auto|].
  destruct (k =? capacity u) eqn:F.
  - apply N.eqb_eq in F. destruct (IH Heql) as [T L].
    split; [exact (eq_trans F T)|].
    apply Forall_app. split; [exact L|]. constructor; [rewrite <- B,F,T; reflexivity|constructor].
  - apply app_eq_nil in Heql as [_ Z]. discriminate.
Qed.

Theorem next_sent_block initial_context events c t fs x r event :
  send initial_context events c t fs x r ->
  In event events -> selected event <> capacity (current initial_context) ->
  exists k, starts_with arbitrary c x k.
Proof.
  intros [log [C E]] I D. destruct log as [|a log].
  - destruct (unchanged _ _ _ _ C) as [_ L]. rewrite Forall_forall in L.
    exfalso. apply D, L, I.
  - eexists. exact (changed_before_block _ _ _ _ _ _ E).
Qed.

(** When the encoder has started, applying received settings produces
    an ACK before the next block. The event uses that peer setting. *)
Definition confirmed_event (t : session) k :=
  Confirmed (limit (HFH2ControlSettings.peer (HFH2ControlSync.effective t))) k.

Theorem encoder_ack who s ps writes t k c es d u fs x r :
  started s = true ->
  progress who s (Incoming (Settings ps)) writes t ->
  send c (confirmed_event t k :: es) d u fs x r ->
  k <> capacity (current c) ->
  writes = [Ack] /\ exists n, starts_with arbitrary d x n.
Proof.
  intros S P R D. destruct (settings_now _ _ _ _ _ P) as [_ [H _]].
  split; [exact (H S)|].
  eapply next_sent_block with (event := confirmed_event t k); [exact R|now left|exact D].
Qed.

Theorem update_wire n p m t h tail k y r :
  flag h 7 = false -> flag h 6 = false -> flag h 5 = true ->
  integer (size_bound p) 5 (h::tail) = Some (k,y) -> k <= m ->
  parse n p m true (resize k t) y = Some r ->
  parse (S n) p m true t (h::tail) = Some (prepend_size k r).
Proof.
  intros A B C I L R. cbn [parse]. unfold update.
  rewrite A,B,C. cbn [negb andb]. rewrite I,(proj2 (N.leb_le _ _) L),R.
  reflexivity.
Qed.

Theorem table_cost t :
  used (entries t) = fold_right N.add 0 (map cost (entries t)).
Proof. destruct t as [k rows]. cbn [entries]. induction rows; cbn; congruence. Qed.

(** Appendix C. Reconstruct the exact dynamic entries, newest first,
    after each block. Sizes are in uncompressed octets plus overhead. *)
Fixpoint snapshots c xs : option (list (list field * N)) :=
  match xs with
  | [] => Some []
  | x::tail =>
    match receive arbitrary c x with
    | None => None
    | Some r =>
        let rows := entries (final r) in
        option_map (cons (rows,used rows)) (snapshots (next c r) tail)
    end
  end.

Example literal_state :
  snapshots HFHpack.initial [v_c21_bytes] = Some [(v_c21_fields,55)].
Proof. vm_compute. reflexivity. Qed.

Definition request_states :=
  let auth := skipn 3 v_c31_fields in
  let cache := skipn 4 v_c32_fields ++ auth in
  [(auth,57); (cache,110); (skipn 4 v_c33_fields ++ cache,164)].

Example request_snapshots :
  snapshots HFHpack.initial [v_c31_bytes;v_c32_bytes;v_c33_bytes] = Some request_states /\
  snapshots HFHpack.initial [v_c41_bytes;v_c42_bytes;v_c43_bytes] = Some request_states.
Proof. vm_compute. split; reflexivity. Qed.

Definition response_states :=
  let first := rev expected1 in
  let second := firstn 1 expected2 ++ firstn 3 first in
  let third := rev (skipn 4 expected3) ++ firstn 1 (skipn 2 expected3) in
  [(first,222); (second,222); (third,215)].

Example response_snapshots :
  snapshots small [c51;c52;c53] = Some response_states /\
  snapshots small [c61;c62;c63] = Some response_states.
Proof. vm_compute. split; reflexivity. Qed.

(** Optional provenance policy. A None label explicitly marks an entry
    public. Drop labels from the same end of the table as evicted rows. *)
Section Provenance.
Context {principal : Type}.
Definition permitted (who owner : option principal) := owner = None \/ owner = who.
Definition labels_for (t : table) (labels : list (option principal)) :=
  length labels = length (entries t).
Definition add_label t f (owner : option principal) labels :=
  firstn (length (entries (insert f t))) (owner::labels).

Lemma fit_length rows : forall n, (length (fit n rows) <= length rows)%nat.
Proof.
  induction rows as [|f rows IH]; intros n; cbn; [lia|].
  destruct (_ <=? _); cbn; [apply le_n_S,IH|lia].
Qed.

Theorem labels_insert t labels f owner :
  labels_for t labels -> labels_for (insert f t) (add_label t f owner labels).
Proof.
  unfold labels_for,add_label. intros L. rewrite length_firstn.
  apply Nat.min_l. cbn [length]. rewrite L. exact (fit_length (f::entries t) (capacity t)).
Qed.

Theorem labels_resize t labels k :
  labels_for t labels ->
  labels_for (resize k t) (firstn (length (entries (resize k t))) labels).
Proof.
  unfold labels_for. intros L. rewrite length_firstn. apply Nat.min_l.
  rewrite L. apply fit_length.
Qed.

Theorem private_origin labels a b i :
  a <> b -> 62 <= i ->
  nth_error labels (N.to_nat (i-62)) = Some (Some b) ->
  ~ may_use permitted labels (Some a) i.
Proof.
  intros D L E. eapply unshared; [exact L|exact E|].
  unfold permitted. intros [H|H]; congruence.
Qed.

Theorem public_origin labels a i :
  62 <= i -> nth_error labels (N.to_nat (i-62)) = Some None ->
  may_use permitted labels (Some a) i.
Proof. intros I E. right. split; [exact I|]. exists None. split; [exact E|now left]. Qed.
End Provenance.
