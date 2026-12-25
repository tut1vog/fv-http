(** * Runs of a Clight function to its return

    [trail ge K s l v m]: an execution (steps of CompCert's
    [Clight.step2]) from the state [s] that goes through the states [l]
    and reaches a return to the continuation [K], with the value [v] and
    the memory [m]; this is the first return to [K].  [ret_to ge K s v m]:
    there is one.  Nothing says that the execution exists or ends: what is
    proved with it is about the calls that return.

    - [split_call]: a run from inside a call goes through the return of
      that call.  So the contract of a callee, itself a statement about
      [ret_to], can be used at each of its calls;
    - [Post ge K0 P s]: every such run from [s] ends with [P].  The lemmas
      [p_*] take one step of the function each;
    - [the_run], an instance of [Run], is the list of states of one whole
      execution, and [ran K s v m]: the run from [s] to the return is a
      part of it.  [Post] is about those runs, and its [P] may speak of
      [the_run]: so a result can say that a function was called in this
      very execution ([Enters]).  A result for every [the_run] is one for
      every execution ([post_ret]). *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs Smallstep.
From compcert Require Import Ctypes Cop Clight.
Import ListNotations.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with lstmt_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_lstmt_ind from stmt_ind2, lstmt_ind2.

Section Run.
  Variable ge : genv.

  Inductive trail (K : cont) : state -> list state -> val -> mem -> Prop :=
  | T_here v m : trail K (Returnstate v K m) [] v m
  | T_step s t s1 l v m : (forall v' m', s <> Returnstate v' K m') -> step2 ge s t s1 -> trail K s1 l v m -> trail K s (s :: l) v m.
  Definition ret_to (K : cont) (s : state) (v : val) (m : mem) : Prop := exists l, trail K s l v m.
  Lemma RT_here K v m : ret_to K (Returnstate v K m) v m.
  Proof. exists []. constructor. Qed.
  Lemma RT_step K s t s1 v m : (forall v' m', s <> Returnstate v' K m') -> step2 ge s t s1 -> ret_to K s1 v m -> ret_to K s v m.
  Proof. intros N S [l R]. exists (s :: l). econstructor; eassumption. Qed.

  (** ** The continuation of a call stays below what the callee does *)

  Inductive sfx (K1 : cont) : cont -> Prop :=
  | X_refl : sfx K1 K1
  | X_seq s k : sfx K1 k -> sfx K1 (Kseq s k)
  | X_loop1 a b k : sfx K1 k -> sfx K1 (Kloop1 a b k)
  | X_loop2 a b k : sfx K1 k -> sfx K1 (Kloop2 a b k)
  | X_switch k : sfx K1 k -> sfx K1 (Kswitch k)
  | X_call o f e le k : sfx K1 k -> sfx K1 (Kcall o f e le k).

  Fixpoint ksize (k : cont) : nat :=
    match k with
    | Kstop => O
    | Kseq _ k | Kloop1 _ _ k | Kloop2 _ _ k | Kswitch k | Kcall _ _ _ _ k => S (ksize k)
    end.
  Lemma sfx_size a b : sfx a b -> (ksize a <= ksize b)%nat.
  Proof. induction 1; cbn; lia. Qed.

  Definition callk (k : cont) : Prop := exists o f e le k', k = Kcall o f e le k'.

  Lemma sfx_to_call K1 k : callk K1 -> sfx K1 k -> sfx K1 (call_cont k).
  Proof. intros (o & f & e & le & k' & ->) H. induction H; cbn; auto; constructor; auto. Qed.
  Lemma sfx_of_call K1 k : callk K1 -> sfx K1 (call_cont k) -> sfx K1 k.
  Proof. intros (o & f & e & le & k' & ->) H. induction k; cbn in H; auto; constructor; auto. Qed.

  Lemma call_cont_idem k : call_cont (call_cont k) = call_cont k.
  Proof. induction k; cbn; auto. Qed.
  Lemma is_call_same k : is_call_cont k -> call_cont k = k.
  Proof. destruct k; cbn; intros H; contradiction || reflexivity. Qed.

  Lemma find_label_cont lbl :
    (forall s k s' k', find_label lbl s k = Some (s', k') -> call_cont k' = call_cont k) /\
    (forall ls k s' k', find_label_ls lbl ls k = Some (s', k') -> call_cont k' = call_cont k).
  Proof.
    apply stmt_lstmt_ind; cbn; intros; try discriminate;
      repeat match goal with
      | H : (match find_label ?l ?s ?k with _ => _ end) = Some _ |- _ => destruct (find_label l s k) as [[? ?]|] eqn:?
      | H : (if ?c then _ else _) = Some _ |- _ => destruct c
      | H : Some _ = Some _ |- _ => injection H as <- <-
      | IH : forall k s' k', find_label _ ?s k = Some (s', k') -> _, H : find_label _ ?s _ = Some _ |- _ => apply IH in H; cbn in H
      | IH : forall k s' k', find_label_ls _ ?s k = Some (s', k') -> _, H : find_label_ls _ ?s _ = Some _ |- _ => apply IH in H; cbn in H
      end; auto.
  Qed.

  Definition Inside (K1 : cont) (s : state) : Prop :=
    match s with
    | State _ _ k _ _ _ => sfx K1 (call_cont k)
    | Callstate _ _ k _ => is_call_cont k /\ sfx K1 k
    | Returnstate _ k _ => is_call_cont k /\ sfx K1 k
    end.

  Lemma call_cont_is k : is_call_cont (call_cont k).
  Proof. induction k; cbn; auto. Qed.

  Lemma inside_step K1 s t s' : callk K1 -> Inside K1 s -> (forall v m, s <> Returnstate v K1 m) -> step2 ge s t s' -> Inside K1 s'.
  Proof.
    intros C I N S. unfold step2 in S.
    inv S; cbn [Inside call_cont] in *; auto;
      try (split; [cbn; auto using call_cont_is|]); auto;
      try (destruct I as [I1 I2]); auto;
      try (rewrite is_call_same in I by assumption; auto; fail).
    - constructor. apply sfx_of_call; auto.
    - match goal with H : find_label _ _ _ = Some _ |- _ => apply (proj1 (find_label_cont _)) in H; rewrite H, call_cont_idem end. exact I.
    - apply sfx_to_call; auto.
    - apply sfx_to_call; auto. inv I2; [exfalso; eapply N; reflexivity|assumption].
  Qed.

  Theorem split_call K0 K1 s v m : callk K1 -> (ksize K0 < ksize K1)%nat -> Inside K1 s -> forall l, trail K0 s l v m ->
    exists v1 m1 l1 l2, l = l1 ++ l2 /\ trail K1 s l1 v1 m1 /\ trail K0 (Returnstate v1 K1 m1) l2 v m.
  Proof.
    intros C L I l R. revert I. induction R as [v m|s t s1 l v m N St R IH]; intros I.
    - destruct I as [_ I]. apply sfx_size in I. lia.
    - assert (D : (exists v1 m1, s = Returnstate v1 K1 m1) \/ forall v1 m1, s <> Returnstate v1 K1 m1).
      { destruct s as [f x k e le mm|fd args k mm|r k mm]; [right; discriminate|right; discriminate|].
        assert (X : k = K1 \/ k <> K1).
        { destruct (Nat.eq_dec (ksize k) (ksize K1)) as [E|E]; [|right; congruence].
          left. destruct I as [_ I]. inv I; auto; exfalso;
            match goal with H : sfx _ _ |- _ => apply sfx_size in H; cbn in E; lia end. }
        destruct X as [->|X]; [left; eauto|right; congruence]. }
      destruct D as [(v1 & m1 & ->)|D].
      + exists v1, m1, [], (Returnstate v1 K1 m1 :: l). split; [reflexivity|]. split; [constructor|]. econstructor; eassumption.
      + destruct (IH (inside_step _ _ _ _ C I D St)) as (v1 & m1 & l1 & l2 & -> & R1 & R2). exists v1, m1, (s :: l1), l2. split; [reflexivity|]. split; [|exact R2].
        econstructor; eassumption.
  Qed.

  (** ** What holds at the end of every run *)

  Class Run : Type := the_run : list state.

  Definition ran {TR : Run} (K : cont) (s : state) (v : val) (m : mem) : Prop :=
    exists pre l post, the_run = pre ++ l ++ post /\ trail K s l v m.
  Lemma ran_ret {TR : Run} K s v m : ran K s v m -> ret_to K s v m.
  Proof. intros (pre & l & post & _ & R). exists l. exact R. Qed.

  (** In this execution, [fd] was called with [args], and it returned with
      the memory [m']. *)
  Definition Enters {TR : Run} (fd : fundef) (args : list val) (m' : mem) : Prop :=
    exists K m1 v1, is_call_cont K /\ ran K (Callstate fd args K m1) v1 m'.

  Section Post.
    Context {TR : Run}.
    Variable K0 : cont.
    Variable P : val -> mem -> Prop.
    Definition Post (s : state) : Prop := forall v m, ran K0 s v m -> P v m.

    Lemma p_ret v m : P v m -> Post (Returnstate v K0 m).
    Proof. intros H v' m' (pre & l & post & _ & R). inv R; [exact H|]. exfalso. match goal with N : forall _ _, _ <> _ |- _ => eapply N; reflexivity end. Qed.

    Lemma p_step s : (forall v m, s <> Returnstate v K0 m) -> (forall t s1, step2 ge s t s1 -> Post s1) -> Post s.
    Proof.
      intros N H v m (pre & l & post & Q & R). inv R; [exfalso; eapply N; reflexivity|]. match goal with T : trail _ _ ?l0 _ _ |- _ => apply (H _ _ ltac:(eassumption)); exists (pre ++ [s]), l0, post; split; [|exact T] end.
      rewrite Q, <- app_assoc. reflexivity.
    Qed.

    Variable f : function.
    Local Notation E := empty_env.

    Ltac one := apply p_step; [discriminate|]; intros t s1' St; unfold step2 in St; inv St;
      repeat match goal with H : _ \/ _ |- _ => destruct H; try discriminate end; try contradiction; try discriminate.

    Lemma p_seq s1 s2 k e le m : Post (State f s1 (Kseq s2 k) e le m) -> Post (State f (Ssequence s1 s2) k e le m).
    Proof. intros H. one. exact H. Qed.
    Lemma p_skip s k e le m : Post (State f s k e le m) -> Post (State f Sskip (Kseq s k) e le m).
    Proof. intros H. one. exact H. Qed.
    Lemma p_set id a k e le m : (forall v, eval_expr ge e le m a v -> Post (State f Sskip k e (PTree.set id v le) m)) ->
      Post (State f (Sset id a) k e le m).
    Proof. intros H. one. auto. Qed.
    Lemma p_assign a1 a2 k e le m :
      (forall b o bf v2 v m', eval_lvalue ge e le m a1 b o bf -> eval_expr ge e le m a2 v2 ->
         sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc ge (typeof a1) m b o bf v m' -> Post (State f Sskip k e le m')) ->
      Post (State f (Sassign a1 a2) k e le m).
    Proof. intros H. one. eauto. Qed.
    Lemma p_if a s1 s2 k e le m : (forall v b, eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b ->
        Post (State f (if b then s1 else s2) k e le m)) -> Post (State f (Sifthenelse a s1 s2) k e le m).
    Proof. intros H. one. eauto. Qed.
    Lemma p_return a k le m : (forall v2 v, eval_expr ge E le m a v2 -> sem_cast v2 (typeof a) (fn_return f) m = Some v ->
        Post (Returnstate v (call_cont k) m)) -> Post (State f (Sreturn (Some a)) k E le m).
    Proof.
      intros H. one. change (blocks_of_env ge E) with (@nil (block * Z * Z)) in *.
      match goal with F : Mem.free_list _ _ = Some _ |- _ => injection F as <- end. eauto.
    Qed.
    Lemma p_return0 k le m : Post (Returnstate Vundef (call_cont k) m) -> Post (State f (Sreturn None) k E le m).
    Proof.
      intros H. one. change (blocks_of_env ge E) with (@nil (block * Z * Z)) in *.
      match goal with F : Mem.free_list _ _ = Some _ |- _ => injection F as <- end. exact H.
    Qed.
    (** One round of [while (a) s]: out of the loop, or through [s], which
        ends normally or with [continue]. *)
    Lemma p_while a s k e le m :
      (forall v b, eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b ->
         if b then Post (State f s (Kloop1 (Ssequence (Sifthenelse a Sskip Sbreak) s) Sskip k) e le m) else Post (State f Sskip k e le m)) ->
      Post (State f (Swhile a s) k e le m).
    Proof.
      intros H. unfold Swhile. one. apply p_seq. apply p_if. intros v b Ev B. specialize (H v b Ev B). destruct b.
      - apply p_skip. exact H.
      - one. one. exact H.
    Qed.
    Lemma p_again a s x k e le m : x = Sskip \/ x = Scontinue -> Post (State f (Swhile a s) k e le m) ->
      Post (State f x (Kloop1 (Ssequence (Sifthenelse a Sskip Sbreak) s) Sskip k) e le m).
    Proof. intros X H. destruct X as [-> | ->]; one; one; exact H. Qed.
    Lemma p_continue s k e le m : Post (State f Scontinue k e le m) -> Post (State f Scontinue (Kseq s k) e le m).
    Proof. intros H. one. exact H. Qed.
    Lemma p_back id v e le k m : Post (State f Sskip k e (set_opttemp id v le) m) ->
      K0 <> Kcall id f e le k -> Post (Returnstate v (Kcall id f e le k) m).
    Proof. intros H N. apply p_step; [intros v0 m0 X; injection X; intros; apply N; congruence|]. intros t s1 St. unfold step2 in St. inv St. exact H. Qed.
    Lemma p_entry args k m : (forall e le m1, function_entry2 ge f args m e le m1 -> Post (State f (fn_body f) k e le m1)) ->
      Post (Callstate (Internal f) args k m).
    Proof. intros H. one. auto. Qed.
    (** Enter the callee, or use what is known of its runs. *)
    Lemma p_call id a al k e le m tl tr cc : classify_fun (typeof a) = fun_case_f tl tr cc ->
      (forall vf args fd, eval_expr ge e le m a vf -> eval_exprlist ge e le m al tl args -> Genv.find_funct ge vf = Some fd ->
         Post (Callstate fd args (Kcall id f e le k) m)) -> Post (State f (Scall id a al) k e le m).
    Proof.
      intros T H. one. match goal with C : classify_fun _ = _ |- _ => rewrite T in C; inv C end. eauto.
    Qed.
    Lemma p_use fd args id e le k m : (ksize K0 <= ksize k)%nat ->
      (forall v m', ran (Kcall id f e le k) (Callstate fd args (Kcall id f e le k) m) v m' ->
         Post (State f Sskip k e (set_opttemp id v le) m')) ->
      Post (Callstate fd args (Kcall id f e le k) m).
    Proof.
      intros L H v m1 (pre & l & post & Q & R).
      assert (C : callk (Kcall id f e le k)) by (repeat eexists).
      assert (Z : (ksize K0 < ksize (Kcall id f e le k))%nat) by (cbn; lia).
      assert (J : Inside (Kcall id f e le k) (Callstate fd args (Kcall id f e le k) m)) by (split; [exact I|apply X_refl]).
      destruct (split_call K0 _ _ _ _ C Z J _ R) as (v1 & m2 & l1 & l2 & -> & R1 & R2).
      rewrite <- app_assoc in Q.
      assert (En : ran (Kcall id f e le k) (Callstate fd args (Kcall id f e le k) m) v1 m2) by (exists pre, l1, (l2 ++ post); split; [exact Q|exact R1]).
      refine (p_back id v1 e le k m2 (H _ _ En) _ _ _ (ex_intro _ (pre ++ l1) (ex_intro _ l2 (ex_intro _ post (conj _ R2))))); [|rewrite Q, <- app_assoc; reflexivity]. intros ->. cbn in L. lia.
    Qed.
  End Post.

  Lemma ran_all K s l v m : trail K s l v m -> ran (TR := l) K s v m.
  Proof. intros R. exists [], l, []. split; [rewrite app_nil_r; reflexivity|exact R]. Qed.

  (** What holds at the end of every run holds at the end of this one. *)
  Lemma post_ret K0 P s v m : (forall TR : Run, Post K0 P s) -> ret_to K0 s v m -> P v m.
  Proof. intros H [l R]. exact (H l _ _ (ran_all _ _ _ _ _ R)). Qed.
  Lemma posted K0 P s : (forall TR : Run, Post K0 P s) -> forall v m, ret_to K0 s v m -> P v m.
  Proof. intros H v m. exact (post_ret K0 P s v m H). Qed.
End Run.
