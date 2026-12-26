(** Link the optional argument and quoted-pair grammar to Cache.cc. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules Cache
  HFResource HFVia HFSyntax HFCachePolicy.
Import ListNotations.

Lemma token_without_equal n : matches token n -> ~ In EQ n.
Proof. apply no_char. vm_compute. reflexivity. Qed.
Lemma no_argument n : matches token n -> split_first EQ n = None.
Proof.
  intros T. destruct (split_first EQ n) as [[l r]|] eqn:E; auto.
  exfalso. apply (token_without_equal n T).
  apply split_first_spec in E. subst. apply in_or_app. right. left. reflexivity.
Qed.
Lemma trimmed e : Solid COMMA e -> trim e = e.
Proof.
  intros S. pose proof (trim_solid COMMA e [] [] S (Forall_nil _) (Forall_nil _)) as X.
  cbn [List.app] in X. rewrite app_nil_r in X. assumption.
Qed.
Lemma quoted_value v x : Quoted v x -> unquote x = v.
Proof.
  intros [t [Q ->]]. cbn [unquote]. rewrite rev_app_distr.
  change (unesc (rev (rev t)) = v). rewrite rev_involutive. induction Q as [|b s w B _ IH|b s w B _ IH]; [reflexivity| |].
  - cbn [unesc]. rewrite (proj1 (qd_plain b B)), IH. reflexivity.
  - cbn [unesc]. change (byte_eqb BSL x5c) with true. cbv iota. rewrite IH. reflexivity.
Qed.
Lemma token_value v : matches token v -> unquote v = v.
Proof.
  intros T. pose proof (no_char DQ token _ ltac:(vm_compute; reflexivity) T) as N.
  destruct v as [|b v]; [reflexivity|]. cbn [unquote].
  destruct (byte_eqb b x22) eqn:E; [|reflexivity]. apply byte_eqb_eq in E.
  subst. exfalso. apply N. left. reflexivity.
Qed.
Theorem read_surface n a w : surface n a w -> parse_dir w = meaning n a.
Proof.
  intros [T S]. unfold parse_dir. change x3d with EQ.
  destruct a as [|v|v].
  - subst. rewrite (no_argument n T). reflexivity.
  - destruct S as [V ->]. rewrite split_first_app by exact (token_without_equal _ T).
    rewrite (trimmed _ (proj1 (solid_token _ T))), (trimmed _ (proj1 (solid_token _ V))),
      (token_value _ V). reflexivity.
  - destruct S as (x & V & ->). rewrite split_first_app by exact (token_without_equal _ T).
    rewrite (trimmed _ (proj1 (solid_token _ T))),
      (trimmed _ (solid_quoted COMMA v x eq_refl V)), (quoted_value _ _ V). reflexivity.
Qed.
Lemma solid_argument n x :
  matches token n -> Solid COMMA x -> Solid COMMA (n ++ EQ :: x).
Proof.
  intros T [S [k [y [X Y]]] W]. destruct (proj1 (solid_token _ T)) as [[b [u [E B]]] _ N].
  split.
  - exists b, (u ++ EQ :: x). rewrite E. auto.
  - exists (n ++ EQ :: k), y. rewrite X, <- app_assoc. auto.
  - change (EQ :: x) with ([EQ] ++ x). apply whole_app; [exact N|].
    apply whole_app; [|exact W]. apply whole_plain; [reflexivity|]. repeat constructor.
Qed.
Lemma solid_directive w : element w -> Solid COMMA w.
Proof.
  intros (n & [|v|v] & T & S).
  - subst. exact (proj1 (solid_token _ T)).
  - destruct S as [V ->]. apply solid_argument; [assumption|exact (proj1 (solid_token _ V))].
  - destruct S as (x & V & ->). apply solid_argument; [assumption|eapply solid_quoted; eauto].
Qed.
Theorem field_reader items wire :
  trim wire = wire -> receive items wire ->
  cc [(s_cache_control,wire)] = map parse_dir items.
Proof.
  intros T R. destruct (proj1 (recv_elems element items wire solid_directive T) R) as [E _].
  change (map parse_dir (list_elems [wire]) = map parse_dir items). now rewrite E.
Qed.
