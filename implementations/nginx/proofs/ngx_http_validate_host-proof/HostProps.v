(** * Properties of [host_model] (ngx_http_validate_host)

    Independent of C, CompCert and VST.
    Part 1: lemmas used by the VST proof ([run] composes; bounds).
    Part 2: what an accepted host looks like. *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecHost.
Import ListNotations.
Open Scope Z_scope.

(** ** Part 1: structure of [run] *)

Lemma run_app i l1 l2 a :
  run i (l1 ++ l2) a =
  match run i l1 a with
  | Some a' => run (i + Z.of_nat (length l1)) l2 a'
  | None => None
  end.
Proof.
  revert i a. induction l1 as [|c l1 IH]; intros i a; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - destruct (step i c a); [|reflexivity].
    rewrite IH. destruct (run (i + 1) l1 a0); [|reflexivity].
    f_equal. lia.
Qed.

Lemma run_snoc l c a0 :
  run 0 (l ++ [c]) a0 =
  match run 0 l a0 with
  | Some a => step (Z.of_nat (length l)) c a
  | None => None
  end.
Proof.
  rewrite run_app. destruct (run 0 l a0); [|reflexivity].
  simpl. destruct (step _ c a); reflexivity.
Qed.

Lemma run_prefix_none l1 l2 a0 :
  run 0 l1 a0 = None -> run 0 (l1 ++ l2) a0 = None.
Proof. intro H. rewrite run_app, H. reflexivity. Qed.

(** Bounds on the C locals: [dot_pos], [host_len] stay in [0, n] and
    [port] in [0, 65535]. *)
Definition acc_ok (n : Z) (a : acc) : Prop :=
  0 <= dot a <= n /\ 0 <= hl a <= n /\ 0 <= port a <= 65535.

Lemma init_ok n : 0 <= n -> acc_ok n (init n).
Proof. unfold acc_ok, init; simpl; lia. Qed.

Lemma step_ok n i c a a' :
  0 <= i < n -> 0 <= c <= 255 -> acc_ok n a -> step i c a = Some a' -> acc_ok n a'.
Proof.
  intros Hi Hc (Hd & Hh & Hp) E.
  unfold step, name_step, lit_step, dot_step in E.
  destruct (st a);
  repeat match goal with
  | E : context [if ?b then _ else _] |- _ => destruct b eqn:?
  end; try discriminate; injection E as <-;
  unfold acc_ok, set_st, set_dot, set_hl, set_port, set_up; simpl; try lia.
  all: try match goal with H : (_ <? _) = false |- _ => apply Z.ltb_ge in H end.
  all: unfold is_digit in *; rewrite ?andb_true_iff, ?Z.leb_le in *; lia.
Qed.

(** ** Part 2: what an accepted host looks like

    Indices and lists via [VST.zlist.sublist] (pure list library, no C). *)

From VST.zlist Require Import sublist.

(** Bytes the state machine can ever accept: letters, digits, the punctuation
    in [punct], and % . : [ ]. *)
Definition allowed (c : Z) : bool :=
  is_upper c || is_lower c || is_digit c || is_punct c ||
  existsb (Z.eqb c) [37; 46; 58; 91; 93].

Definition no_dotdot (l : list Z) : Prop :=
  forall k, 0 <= k < Zlength l - 1 -> ~ (Znth k l = 46 /\ Znth (k + 1) l = 46).

(** Invariant of [run 0] over the prefix [l] read so far ([n] = full length). *)
Definition Inv (n : Z) (l : list Z) (a : acc) : Prop :=
  (forall k, 0 <= k < Zlength l -> allowed (Znth k l) = true) /\
  no_dotdot l /\
  (dot a = n \/ (0 <= dot a < Zlength l /\ Znth (dot a) l = 46)) /\
  (st a = HStart -> l = []) /\
  ((st a = HStart \/ st a = HName \/ st a = HLit) -> hl a = n) /\
  ((st a = HName \/ st a = HLit) -> 0 < Zlength l ->
     Znth (Zlength l - 1) l = 46 -> dot a = Zlength l - 1) /\
  ((st a = HEnd \/ st a = HPort) ->
     0 <= hl a <= Zlength l /\
     (0 < hl a -> Znth (hl a - 1) l = 46 -> dot a = hl a - 1)) /\
  0 <= port a <= 65535 /\
  up a = existsb is_upper l.

Lemma Inv_init n : Inv n [] (init n).
Proof.
  unfold Inv, init, no_dotdot; cbn [st dot hl port up].
  rewrite Zlength_nil.
  split; [intros k Hk; lia|].
  split; [intros k Hk; lia|].
  split; [left; auto|].
  split; [auto|].
  split; [auto|].
  split; [intros [H|H]; discriminate|].
  split; [intros [H|H]; discriminate|].
  split; [lia|]. reflexivity.
Qed.

Lemma Znth_snoc_lt (l : list Z) c k :
  0 <= k < Zlength l -> Znth k (l ++ [c]) = Znth k l.
Proof. intro. apply app_Znth1. lia. Qed.

Lemma Znth_snoc_last (l : list Z) c : Znth (Zlength l) (l ++ [c]) = c.
Proof. rewrite app_Znth2 by lia. rewrite Z.sub_diag. reflexivity. Qed.

Lemma Zlength_snoc (l : list Z) c : Zlength (l ++ [c]) = Zlength l + 1.
Proof. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. Qed.

(** Every byte [step] accepts is [allowed]. *)
Lemma step_allowed i c a a' : step i c a = Some a' -> allowed c = true.
Proof.
  unfold step, name_step, lit_step, dot_step, allowed. intro E.
  cbn [existsb]. rewrite !orb_true_iff.
  destruct (st a);
  repeat match goal with
  | E : context [if ?b then _ else _] |- _ => destruct b eqn:?
  end; try discriminate;
  rewrite ?orb_true_iff in *; tauto.
Qed.

(** Everything the invariant needs to know about one step. *)
Lemma step_char i c a a' :
  step i c a = Some a' ->
  (dot a' = dot a \/ (c = 46 /\ dot a' = i)) /\
  (c = 46 -> (st a = HStart \/ st a = HName \/ st a = HLit) /\ dot a <> i - 1 /\
             (st a' = HName \/ st a' = HLit) /\ dot a' = i) /\
  st a' <> HStart /\
  ((st a' = HName \/ st a' = HLit) ->
     (st a = HStart \/ st a = HName \/ st a = HLit) /\ hl a' = hl a) /\
  ((st a' = HEnd \/ st a' = HPort) ->
     ((st a = HEnd \/ st a = HPort) /\ hl a' = hl a /\ dot a' = dot a /\ c <> 46)
     \/ ((st a = HStart \/ st a = HName) /\ c = 58 /\ hl a' = i /\ dot a' = dot a)
     \/ (st a = HLit /\ c = 93 /\ hl a' = i + 1 /\ dot a' = dot a)) /\
  up a' = up a || is_upper c /\
  (0 <= port a <= 65535 -> 0 <= port a' <= 65535).
Proof.
  unfold step, name_step, lit_step, dot_step. intro E.
  destruct (st a) eqn:Est;
  repeat match goal with
  | E : context [if ?b then _ else _] |- _ => destruct b eqn:?
  end; try discriminate; injection E as <-;
  unfold set_st, set_dot, set_hl, set_port, set_up; cbn [st dot hl port up];
  repeat match goal with
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H; subst
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ || _)%bool = true |- _ => apply orb_true_iff in H
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
  end;
  rewrite ?orb_true_r, ?orb_false_r;
  repeat match goal with H : is_upper _ = false |- _ => rewrite H; clear H end;
  rewrite ?orb_false_r;
  unfold is_upper, is_lower, is_digit, is_punct, punct in *;
  repeat split; intros; subst; cbn in *;
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H
  | H : (_ || _)%bool = true |- _ => apply orb_true_iff in H
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end;
  rewrite ?andb_false_iff, ?orb_false_iff, ?Z.leb_gt;
  try (intuition (solve [discriminate | lia | congruence | auto])).
  (* port digit: not upper case *)
  destruct (Z.leb_spec 65 c); [lia|]. rewrite orb_false_r. reflexivity.
Qed.

Lemma step_Inv n l c a a' :
  Zlength l < n -> Inv n l a -> step (Zlength l) c a = Some a' -> Inv n (l ++ [c]) a'.
Proof.
  intros Hlt (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9) E.
  pose proof (step_allowed _ _ _ _ E) as Hal.
  destruct (step_char _ _ _ _ E) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  pose proof (Zlength_nonneg l) as Hi.
  unfold Inv. rewrite !Zlength_snoc.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - (* allowed *)
    intros k Hk. destruct (Z.eq_dec k (Zlength l)) as [->|].
    + rewrite Znth_snoc_last. exact Hal.
    + rewrite Znth_snoc_lt by lia. apply I1. lia.
  - (* no ".." *)
    intros k Hk [Ha Hb]. rewrite Zlength_snoc in Hk.
    destruct (Z.eq_dec (k + 1) (Zlength l)) as [Ek|].
    + rewrite Ek, Znth_snoc_last in Hb. rewrite Znth_snoc_lt in Ha by lia.
      destruct (C2 Hb) as (Hs & Hd & _).
      destruct Hs as [Hs|Hs].
      * rewrite (I4 Hs) in *. rewrite Zlength_nil in *. lia.
      * apply Hd. apply I6; auto; try lia. replace (Zlength l - 1) with k by lia. auto.
    + rewrite !Znth_snoc_lt in * by lia. apply (I2 k); auto. lia.
  - (* dot *)
    destruct C1 as [Ed|[Ec Ed]].
    + rewrite Ed. destruct I3 as [|(? & ?)]; [left; auto|right].
      split; [lia|]. rewrite Znth_snoc_lt by lia. auto.
    + right. rewrite Ed. split; [lia|]. rewrite Znth_snoc_last. auto.
  - (* never back to HStart *)
    intro. contradiction.
  - (* hl untouched before ':' / ']' *)
    intros [Hs|Hs]; [contradiction|].
    destruct (C4 Hs) as (Hs' & Eh). rewrite Eh. apply I5. tauto.
  - (* a trailing '.' is the last dot *)
    intros Hs _ Hc. rewrite Z.add_simpl_r, Znth_snoc_last in Hc.
    destruct (C2 Hc) as (_ & _ & _ & Ed). lia.
  - (* host_len after ':' / ']' *)
    intros Hs. destruct (C5 Hs) as [(Hs' & Eh & Ed & Hc)|[(Hs' & Hc & Eh & Ed)|(Hs' & Hc & Eh & Ed)]].
    + destruct (I7 Hs') as (Hh & Hd). rewrite Eh, Ed. split; [lia|].
      intros Hp Hz. rewrite Znth_snoc_lt in Hz by lia. auto.
    + rewrite Eh, Ed. split; [lia|]. intros Hp Hz.
      rewrite Znth_snoc_lt in Hz by lia.
      destruct Hs' as [Hs'|Hs'].
      * rewrite (I4 Hs'), Zlength_nil in *. lia.
      * apply I6; auto.
    + rewrite Eh. split; [lia|]. intros _ Hz.
      rewrite Z.add_simpl_r, Znth_snoc_last in Hz. lia.
  - auto.
  - rewrite C6, I9, existsb_app. simpl. rewrite orb_false_r. reflexivity.
Qed.

Lemma run_Inv n l a :
  Zlength l <= n -> run 0 l (init n) = Some a -> Inv n l a.
Proof.
  revert a. induction l as [|c l IH] using rev_ind; intros a Hn E.
  - injection E as <-. apply Inv_init.
  - rewrite run_snoc in E. rewrite Zlength_snoc in Hn.
    destruct (run 0 l (init n)) as [a0|] eqn:R; [|discriminate].
    rewrite <- Zlength_correct in E.
    apply step_Inv with (a := a0); auto; try lia.
    apply IH; auto. lia.
Qed.

(** What [host_model] accepts, in terms of the input bytes. *)
Theorem host_model_accepts s h p u :
  host_model s = Some (h, p, u) ->
  0 < h <= Zlength s /\ 0 <= p <= 65535 /\
  (forall k, 0 <= k < Zlength s -> allowed (Znth k s) = true) /\
  no_dotdot s /\
  Znth (h - 1) s <> 46 /\
  u = existsb is_upper s.
Proof.
  unfold host_model. rewrite <- Zlength_correct.
  destruct (run 0 s (init (Zlength s))) as [a|] eqn:R; [|discriminate].
  apply run_Inv in R; [|lia].
  destruct R as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9).
  set (n := Zlength s) in *.
  assert (Hn : 0 <= n) by apply Zlength_nonneg.
  (* host_len is in range, and a '.' just before it is the last dot *)
  assert (P : st a <> HLit ->
              0 <= hl a <= n /\ (0 < hl a -> Znth (hl a - 1) s = 46 -> dot a = hl a - 1)).
  { intro NL. destruct (st a) eqn:Est.
    - assert (n = 0) by (unfold n; rewrite (I4 eq_refl); reflexivity).
      rewrite (I5 (or_introl eq_refl)). lia.
    - rewrite (I5 (or_intror (or_introl eq_refl))). split; [lia|].
      intros. apply I6; auto.
    - contradiction.
    - apply I7; auto.
    - apply I7; auto. }
  unfold finish. intro F.
  assert (NL : st a <> HLit) by (intro E; rewrite E in F; discriminate).
  destruct (P NL) as (Hh & Hd).
  assert (F' : (if (if dot a =? hl a - 1 then hl a - 1 else hl a) =? 0 then None
                else Some ((if dot a =? hl a - 1 then hl a - 1 else hl a), port a, up a))
               = Some (h, p, u)) by (destruct (st a); auto; contradiction).
  clear F.
  destruct (Z.eqb_spec (dot a) (hl a - 1)) as [Ed|Ed].
  - destruct (Z.eqb_spec (hl a - 1) 0) as [Ez|Ez]; [discriminate|].
    injection F' as <- <- <-.
    destruct I3 as [E3|(D1 & E3)]; [lia|].
    repeat split; auto; try lia.
    intro Hz. apply (I2 (hl a - 2)); [lia|]. rewrite Ed in E3. split.
    + replace (hl a - 2) with (hl a - 1 - 1) by lia. auto.
    + replace (hl a - 2 + 1) with (hl a - 1) by lia. auto.
  - destruct (Z.eqb_spec (hl a) 0) as [Ez|Ez]; [discriminate|].
    injection F' as <- <- <-.
    repeat split; auto; try lia.
    all: try (intro Hz; apply Ed; apply Hd; auto; lia).
Qed.

(** ** The host nginx keeps: [out] = the first [h] bytes, lowercased. *)

Lemma tolower_allowed c : allowed c = true -> allowed (tolower c) = true /\ is_upper (tolower c) = false.
Proof.
  unfold tolower. destruct (is_upper c) eqn:U; intro A.
  - unfold is_upper in U. rewrite andb_true_iff, !Z.leb_le in U. split.
    + unfold allowed. apply orb_true_iff; left. apply orb_true_iff; left.
      apply orb_true_iff; left. apply orb_true_iff; right.
      unfold is_lower. apply andb_true_iff. split; apply Z.leb_le; lia.
    + unfold is_upper. apply andb_false_iff. right. apply Z.leb_gt. lia.
  - auto.
Qed.

Lemma tolower_dot c : tolower c = 46 <-> c = 46.
Proof.
  unfold tolower, is_upper. destruct (Z.leb_spec 65 c), (Z.leb_spec c 90); simpl; lia.
Qed.

Theorem accepted_host s h p u :
  host_model s = Some (h, p, u) ->
  let out := map tolower (sublist 0 h s) in
  Zlength out = h /\ 0 < h <= Zlength s /\ 0 <= p <= 65535 /\
  (forall k, 0 <= k < h -> allowed (Znth k out) = true /\ is_upper (Znth k out) = false) /\
  no_dotdot out /\
  Znth (h - 1) out <> 46 /\
  (u = false -> out = sublist 0 h s).
Proof.
  intros M out.
  destruct (host_model_accepts _ _ _ _ M) as (Hh & Hp & Ha & Hdd & Hl & Hu).
  assert (Zo : Zlength out = h) by (unfold out; rewrite Zlength_map, Zlength_sublist; lia).
  assert (Zk : forall k, 0 <= k < h -> Znth k out = tolower (Znth k s)).
  { intros. unfold out. rewrite Znth_map by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia. f_equal. f_equal. lia. }
  split; [auto|]. split; [auto|]. split; [auto|]. split; [|split; [|split]].
  - intros k Hk. rewrite Zk by lia. apply tolower_allowed, Ha. lia.
  - intros k Hk [A B]. rewrite Zo in Hk. rewrite !Zk in * by lia.
    rewrite tolower_dot in A, B. apply (Hdd k); [lia|]. split; auto.
  - rewrite Zk by lia. rewrite tolower_dot. auto.
  - intro U. rewrite Hu in U. unfold out.
    rewrite <- (map_id (sublist 0 h s)) at 2. apply map_ext_in.
    intros x Hx. apply sublist_In in Hx. unfold tolower.
    destruct (is_upper x) eqn:E; auto.
    assert (existsb is_upper s = true) by (apply existsb_exists; eauto). congruence.
Qed.

(** The host contains no '/', '\', NUL or space, no "..", is not "." or
    "..", and has no upper-case letter: safe as one path component. *)
Corollary accepted_host_safe s h p u :
  host_model s = Some (h, p, u) ->
  let out := map tolower (sublist 0 h s) in
  ~ In 47 out /\ ~ In 92 out /\ ~ In 0 out /\ ~ In 32 out /\
  no_dotdot out /\ out <> [46] /\ out <> [46; 46].
Proof.
  intros M out.
  destruct (accepted_host _ _ _ _ M) as (Zo & Hh & _ & Ha & Hdd & Hl & _).
  fold out in Zo, Ha, Hdd, Hl.
  assert (NI : forall c, allowed c = false -> ~ In c out).
  { intros c Hc Hin. apply In_Znth in Hin. destruct Hin as (k & Hk & Ek).
    destruct (Ha k ltac:(lia)) as (A & _). congruence. }
  split; [apply NI; reflexivity|]. split; [apply NI; reflexivity|].
  split; [apply NI; reflexivity|]. split; [apply NI; reflexivity|].
  split; [auto|].
  split; intro E; rewrite E in Hl, Zo; simpl in Zo; apply Hl;
    rewrite <- Zo; reflexivity.
Qed.
