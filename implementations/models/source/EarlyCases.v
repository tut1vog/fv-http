(** * DELTA-IV (B1): the three properties apart, by runs

    - [unique]: a request has at most one final response;
    - [settled]: after an item more for an answered request, the source reads
      nothing more.  This is one part of the life of a message, not all;
    - [right]: what the proxy uses for a request was made for it.

    No two of them give the third: [two_not_right], [two_not_settled],
    [two_not_unique].  The runs:

    - [idle_run]: unique, settled, not right.  The item was made for no
      request, while the connection was not in use.
    - [node_run]: settled, not unique, not right (Node.js by default).
    - [first_run]: Node.js by default, when the first request is slow: its
      response 408 is used for a request that it has not seen.  The proxy is
      the careful one, and has used the connection for nothing before.
    - [spare_run]: settled, not unique, and right: the connection is not used again.
    - [on_run]: unique, not settled, and right.
    - [good_run]: early response, body read after it, the connection used
      again, all three.  So the theorems are not empty.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition unique (sh : list sev) : Prop := forall n a b, emits sh = a ++ Item (Some n) Fin :: b -> ~ In (Item (Some n) Fin) b.
Definition settled (sh : list sev) : Prop := forall a i b n, sh = a ++ Emit i :: b -> i_cause i = Some n -> ended a n -> takes b = [].

(** ** Runs from a script *)
(** The source that does [t], or stops before. *)
Definition upto (t : list sev) : source := fun h => h = firstn (length h) t.
Definition stage_dec (a b : stage) : {a = b} + {a <> b}. Proof. decide equality. Defined.
Definition piece_dec (a b : piece) : {a = b} + {a <> b}. Proof. decide equality; [apply stage_dec|apply Nat.eq_dec]. Defined.
Definition kind_dec (a b : kind) : {a = b} + {a <> b}. Proof. decide equality. Defined.
Definition item_dec (a b : item) : {a = b} + {a <> b}. Proof. decide equality; [apply kind_dec|decide equality; apply Nat.eq_dec]. Defined.
Definition sev_dec (a b : sev) : {a = b} + {a <> b}. Proof. decide equality; [apply piece_dec|apply item_dec]. Defined.
Definition has (p : piece) (l : list piece) : bool := if in_dec piece_dec p l then true else false.
Definition nextb (l : list piece) (p : piece) : bool :=
  match rev l with
  | [] => p_no p =? 0
  | Piece n Last :: _ => p_no p =? S n
  | Piece n g :: _ => (p_no p =? n) && negb (headed g && negb (headed (p_at p))) end.
Lemma nextb_row l p : row l -> nextb l p = true -> row (l ++ [p]).
Proof.
  unfold nextb. destruct p as [m g']. destruct l as [|[n g] l _] using rev_ind; [cbn; rewrite Nat.eqb_eq; intros _ ->; constructor|]. rewrite rev_app_distr. cbn. intros R H.
  destruct g; cbn in H; rewrite ?andb_true_iff, Nat.eqb_eq in H; [destruct H as (-> & _)|destruct H as (-> & H)|subst m]; constructor; auto; try discriminate. intros _ ->. discriminate H.
Qed.
Definition freeb (c : bool) (h : list pev) (p : piece) : bool :=
  match p_no p with 0 => true | S n => has (Piece (S n) Early) (puts h) || has (Piece (S n) Headed) (puts h) || ((length (comes h) =? length (gots h)) && negb (c && has (Piece n Headed) (puts h))) end.
Lemma has_in p l : has p l = true <-> In p l. Proof. unfold has. destruct (in_dec piece_dec p l); intuition discriminate. Qed.
Lemma freeb_free c h p : freeb c h p = true -> free c h p.
Proof.
  unfold freeb, free. intros H n E. rewrite E in H. rewrite !orb_true_iff, andb_true_iff, !has_in, Nat.eqb_eq, negb_true_iff in H. destruct H as [[H|H]|(L & H)]; auto. right. right. split; [exact L|]. intros -> I. apply has_in in I. rewrite I in H. discriminate H.
Qed.
Definition act := (pev + sev)%type.
Definition does (c : bool) (t : list sev) (s : list pev * list sev) (e : act) : option (list pev * list sev) :=
  let (ph, sh) := s in
  if match e with
     | inl (Put p) => nextb (puts ph) p && (p_no p <=? fins (gots ph)) && freeb c ph p
     | inl (Come k) => match nth_error (emits sh) (length (comes ph)) with Some i => if kind_dec (i_kind i) k then true else false | None => false end
     | inl (Got j k) => (j =? fins (gots ph)) && existsb (fun p => p_no p =? j) (puts ph) && match nth_error (comes ph) (length (gots ph)) with Some k' => if kind_dec k' k then true else false | None => false end
     | inl Leave => true
     | inr x => (if list_eq_dec sev_dec (sh ++ [x]) (firstn (length (sh ++ [x])) t) then true else false) &&
         match x with Take p => match nth_error (puts ph) (length (takes sh)) with Some q => if piece_dec q p then true else false | None => false end | _ => true end end
  then Some (match e with inl x => (ph ++ [x], sh) | inr x => (ph, sh ++ [x]) end) else None.
Fixpoint play (c : bool) (t : list sev) (s : list pev * list sev) (l : list act) : option (list pev * list sev) :=
  match l with [] => Some s | e :: r => match does c t s e with Some s' => play c t s' r | None => None end end.
Lemma play_joint c t l : forall s s', joint (pool c) (upto t) (fst s) (snd s) -> play c t s l = Some s' -> joint (pool c) (upto t) (fst s') (snd s').
Proof.
  induction l as [|e l IH]; intros s s' J H; [injection H as <-; exact J|]. cbn [play] in H. destruct (does c t s e) as [s1|] eqn:D; [|discriminate H]. apply (IH s1 s'); [|exact H]. clear IH H.
  destruct s as [ph sh]. cbn [fst snd] in J. assert (Pp : pool c ph) by (destruct (proj1 (joint_said _ _ _ _ J)) as [->|X]; [constructor|exact X]). pose proof (or_all _ _ (pool_orderly c) (or_intror Pp)) as R.
  unfold does in D. match type of D with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate D] end. injection D as <-. destruct e as [[p|k|j k|]|x]; cbn [fst snd].
  - rewrite !andb_true_iff, Nat.leb_le in B. destruct B as ((B1 & B2) & B3). constructor; [exact J|]. constructor; auto; [apply nextb_row; auto|apply freeb_free, B3].
  - destruct (nth_error (emits sh) (length (comes ph))) as [i|] eqn:N; [|discriminate B]. destruct (kind_dec (i_kind i) k) as [<-|]; [|discriminate B]. constructor; auto. constructor. exact Pp.
  - rewrite !andb_true_iff, Nat.eqb_eq in B. destruct B as ((B1 & B2) & B3). destruct (nth_error (comes ph) (length (gots ph))) as [k'|] eqn:N; [|discriminate B3]. destruct (kind_dec k' k) as [->|]; [|discriminate B3].
    apply existsb_exists in B2 as (p & I & E). apply Nat.eqb_eq in E. constructor; auto. rewrite <- E. constructor; auto. lia.
  - constructor; auto. constructor. exact Pp.
  - apply andb_true_iff in B as (B1 & B2). destruct (list_eq_dec sev_dec (sh ++ [x]) (firstn (length (sh ++ [x])) t)) as [U|]; [|discriminate B1]. destruct x as [p|i|]; [|constructor; auto|constructor; auto].
    destruct (nth_error (puts ph) (length (takes sh))) as [q|] eqn:N; [|discriminate B2]. destruct (piece_dec q p) as [->|]; [|discriminate B2]. constructor; auto.
Qed.
Lemma joint_more P (S S' : source) ph sh : (forall h, S h -> S' h) -> joint P S ph sh -> joint P S' ph sh.
Proof. intros M. induction 1; constructor; auto. Qed.
Lemma play_run c t l ph sh (S : source) : (forall h, upto t h -> S h) -> play c t ([], []) l = Some (ph, sh) -> joint (pool c) S ph sh.
Proof. intros M H. apply (joint_more _ _ _ _ _ M). apply (play_joint c t l ([], []) (ph, sh)); [constructor|exact H]. Qed.
Lemma upto_node v w t s : nrun v w t s -> forall h, upto t h -> node v w h.
Proof. intros R h U. apply (node_front v w h (skipn (length h) t) s). assert (Q : h ++ skipn (length h) t = t) by (rewrite <- (firstn_skipn (length h) t) at 2; f_equal; exact U). rewrite Q. exact R. Qed.
Definition wrongb (ph : list pev) (sh : list sev) : bool :=
  existsb (fun m => match nth_error (claims ph) m, nth_error (emits sh) m with Some j, Some i => match i_cause i with Some n => negb (n =? j) | None => true end | _, _ => false end) (seq 0 (length (claims ph))).
Lemma wrongb_wrong ph sh : wrongb ph sh = true -> ~ right ph sh.
Proof.
  intros H R. apply existsb_exists in H as (m & _ & H). destruct (nth_error (claims ph) m) as [j|] eqn:C; [|discriminate H]. destruct (R _ _ C) as (i & N & E). rewrite N, E, Nat.eqb_refl in H. discriminate H.
Qed.
Fixpoint uniqueb (l : list item) : bool :=
  match l with [] => true | i :: r => (match i with Item (Some n) Fin => if in_dec item_dec i r then false else true | _ => true end) && uniqueb r end.
Lemma uniqueb_ok sh : uniqueb (emits sh) = true <-> unique sh.
Proof.
  unfold unique. generalize (emits sh) as l. induction l as [|i l IH]; cbn; [split; [intros _ n [|] ? Q; discriminate Q|reflexivity]|]. rewrite andb_true_iff, IH. split.
  - intros (A & B) n [|x a] b Q; injection Q as -> ->; [destruct (in_dec item_dec (Item (Some n) Fin) b); [discriminate A|assumption]|apply (B n a b eq_refl)].
  - intros H. split; [|intros n a b ->; exact (H n (i :: a) b eq_refl)]. destruct i as [[n|] []]; auto. destruct (in_dec item_dec (Item (Some n) Fin) l) as [I|]; [destruct (H n [] l eq_refl I)|reflexivity].
Qed.

Abbreviation P x := (inl (Put x)) (only parsing).
Abbreviation U j k := [inl (Come k); inl (Got j k)] (only parsing).
Abbreviation T x := (inr (Take x)) (only parsing).
Abbreviation E n k := (inr (Emit (Item (Some n) k))) (only parsing).
Abbreviation E' o k := (inr (Emit (Item o k))) (only parsing).
Definition whole (n : nat) := Piece n Last. Definition head (n : nat) := Piece n Headed.

(** An item for no request, while the connection rests.  The proxy finds
    nothing there when it takes the connection again: the item is on its way. *)
Definition idle_t : list sev := [Take (whole 0); Emit (Item (Some 0) Fin); Emit (Item None Fin); Shut].
Example idle_run : exists ph, joint (pool true) (upto idle_t) ph idle_t /\ unique idle_t /\ settled idle_t /\ ~ right ph idle_t.
Proof.
  eexists. split; [|split; [apply uniqueb_ok; reflexivity|split]].
  - eapply (play_run true idle_t ([P (whole 0); T (whole 0); E 0 Fin] ++ U 0 Fin ++ [inr (Emit (Item None Fin)); P (whole 1)] ++ U 1 Fin ++ [inr Shut])); [auto|vm_compute; reflexivity].
  - intros a i b n Q _ _. destruct a as [|x [|y [|z [|w a]]]]; try discriminate Q; try (injection Q; intros; subst; reflexivity). destruct a; discriminate Q.
  - apply wrongb_wrong. vm_compute. reflexivity.
Qed.
Lemma sh1_settled : settled sh1.
Proof. intros a i b n Q C En. refine (node_closes _ _ _ _ sh1_node _ a i b n Q C En). split; [constructor|]. intros [|x [|y [|z [|w a']]]] b' p Q'; try discriminate Q'; [injection Q' as <- _; cbn; lia|destruct a'; discriminate Q']. Qed.
Example node_run : joint (pool false) (node true false) ph1 sh1 /\ settled sh1 /\ ~ unique sh1 /\ ~ right ph1 sh1.
Proof.
  split; [|split; [exact sh1_settled|split]].
  - eapply (play_run false sh1 ([P (head 0); T (head 0); E 0 Fin] ++ U 0 Fin ++ [P (whole 0); P (whole 1); E 0 Fin] ++ U 1 Fin ++ [inr Shut; inl Leave])); [exact (upto_node _ _ _ _ sh1_node)|vm_compute; reflexivity].
  - rewrite <- uniqueb_ok. vm_compute. discriminate.
  - apply wrongb_wrong. vm_compute. reflexivity.
Qed.
(** The same source, before any request. *)
Definition first_t : list sev := [Emit (Item None Fin); Shut].
Example first_run : exists ph, joint (pool true) (node true true) ph first_t /\ unique first_t /\ claims ph = [0] /\ ~ right ph first_t.
Proof.
  assert (R : nrun true true first_t (Nst None None [] false Dead)).
  { apply (NRS _ _ [Emit (Item None Fin)] (Nst None None [] false Dead) [Shut]); [|apply NShut]. apply (NRS _ _ [] (Nst None None [] false (Err None)) [Emit (Item None Fin)]); [|apply NErrFin; reflexivity].
    apply (NRS _ _ [] n0 []); [constructor|apply (NOpen _ _ n0); reflexivity]. }
  eexists. split; [eapply (play_run true first_t ([E' None Fin; P (whole 0)] ++ U 0 Fin ++ [inr Shut])); [exact (upto_node _ _ _ _ R)|vm_compute; reflexivity]|]. split; [apply uniqueb_ok; reflexivity|split; [reflexivity|]]. apply wrongb_wrong. vm_compute. reflexivity.
Qed.
(** The same source, with a proxy that does not use the connection again. *)
Example spare_run : exists ph, joint (pool true) (node true false) ph sh1 /\ settled sh1 /\ ~ unique sh1 /\ right ph sh1.
Proof.
  assert (J : exists ph, joint (pool true) (node true false) ph sh1).
  { eexists. eapply (play_run true sh1 ([P (head 0); T (head 0); E 0 Fin] ++ U 0 Fin ++ [P (whole 0); E 0 Fin; inl (Come Fin); inr Shut; inl Leave])); [exact (upto_node _ _ _ _ sh1_node)|vm_compute; reflexivity]. }
  destruct J as (ph & J). exists ph. split; [exact J|]. split; [exact sh1_settled|]. split; [rewrite <- uniqueb_ok; vm_compute; discriminate|exact (pool_late _ _ _ (node_weak true false (or_intror eq_refl)) J)].
Qed.
(** A source that reads on after such an item. *)
Definition on_t : list sev := [Take (head 0); Emit (Item (Some 0) Fin); Emit (Item (Some 0) Part); Take (whole 0)].
Example on_run : exists ph, joint (pool true) (upto on_t) ph on_t /\ unique on_t /\ ~ settled on_t /\ right ph on_t.
Proof.
  eexists. split; [|split; [apply uniqueb_ok; reflexivity|split]].
  - eapply (play_run true on_t ([P (head 0); T (head 0); E 0 Fin] ++ U 0 Fin ++ [P (whole 0); E 0 Part; T (whole 0)])); [auto|vm_compute; reflexivity].
  - intros H. discriminate (H [Take (head 0); Emit (Item (Some 0) Fin)] (Item (Some 0) Part) [Take (whole 0)] 0 eq_refl eq_refl ltac:(left; reflexivity)).
  - intros [|[|m]] j C; cbn in C; try discriminate C; try (destruct m; discriminate C). injection C as <-. exists (Item (Some 0) Fin). split; reflexivity.
Qed.
(** Two requests with bodies, each answered early, on one connection. *)
Definition good_t : list sev := [Take (head 0); Emit (Item (Some 0) Inter); Emit (Item (Some 0) Part); Emit (Item (Some 0) Fin); Take (whole 0); Take (head 1); Emit (Item (Some 1) Fin); Take (whole 1); Shut].
Lemma good_node v : exists s, nrun v false good_t s.
Proof.
  eexists. change good_t with ((((((((([] ++ [Take (head 0)]) ++ [Emit (Item (Some 0) Inter)]) ++ [Emit (Item (Some 0) Part)]) ++ [Emit (Item (Some 0) Fin)]) ++ [Take (whole 0)]) ++ [Take (head 1)]) ++ [Emit (Item (Some 1) Fin)]) ++ [Take (whole 1)]) ++ [Shut]).
  repeat (eapply NRS); [apply NR0|..]; try (apply NShut); econstructor; cbn; repeat split; try reflexivity; try discriminate.
Qed.
Example good_run : exists ph, joint (pool false) (node false false) ph good_t /\ unique good_t /\ claims ph = [0; 0; 0; 1] /\ right ph good_t.
Proof.
  destruct (good_node false) as (s & R). assert (J : exists ph, joint (pool false) (node false false) ph good_t /\ claims ph = [0; 0; 0; 1]).
  { eexists. split; [eapply (play_run false good_t ([P (head 0); T (head 0); E 0 Inter; E 0 Part; E 0 Fin] ++ U 0 Inter ++ U 0 Part ++ U 0 Fin ++ [P (whole 0); P (head 1); T (whole 0); T (head 1); E 1 Fin] ++ U 1 Fin ++ [P (whole 1); T (whole 1); inr Shut])); [exact (upto_node _ _ _ _ R)|vm_compute; reflexivity]|reflexivity]. }
  destruct J as (ph & J & C). exists ph. split; [exact J|]. split; [apply uniqueb_ok; reflexivity|]. split; [exact C|]. exact (node_quiet_right _ _ _ _ (pool_orderly _) J).
Qed.

(** ** No two of the three give the third *)
Theorem two_not_right : ~ (forall P S ph sh, orderly P -> joint P S ph sh -> unique sh -> settled sh -> right ph sh).
Proof. intros H. destruct idle_run as (ph & J & U & L & N). exact (N (H _ _ _ _ (pool_orderly true) J U L)). Qed.
Theorem two_not_settled : ~ (forall P S ph sh, orderly P -> joint P S ph sh -> unique sh -> right ph sh -> settled sh).
Proof. intros H. destruct on_run as (ph & J & U & N & R). exact (N (H _ _ _ _ (pool_orderly true) J U R)). Qed.
Theorem two_not_unique : ~ (forall P S ph sh, orderly P -> joint P S ph sh -> settled sh -> right ph sh -> unique sh).
Proof. intros H. destruct spare_run as (ph & J & L & N & R). exact (N (H _ _ _ _ (pool_orderly true) J L R)). Qed.
