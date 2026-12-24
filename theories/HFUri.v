(** * HF-I-D, Location and URI references (HF36)

    RFC 9110 §10.2.2 has the value of Location resolved against the target
    URI as RFC 3986 §5 says, and lets a redirect inherit the fragment.
    Until now that was a parameter ([HFMethod.a_resolve], the [resolve] of
    [HFStatus.Follows]); here it is defined: [parse_ref] (§5.2.1, by the
    expression of Appendix B), [remove_dots] (§5.2.4), [resolve] (§5.2.2,
    §5.2.3, the strict form) and [print_ref] (§5.3).  All examples of
    RFC 3986 §5.4 are checked. *)

From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFStatus.
Import ListNotations.
Local Open Scope list_scope.

Definition B (s : string) : bytes := list_byte_of_string s.
Arguments B s%_string.

(** ** Components *)
Record uref := mkRef {
  u_sch : option bytes; u_auth : option bytes; u_path : bytes; u_qry : option bytes; u_frag : option bytes }.

Definition SLASH : byte := x2f.
Definition cut (sep : byte) (u : bytes) : bytes * option bytes :=
  match split_first sep u with Some (a, r) => (a, Some r) | None => (u, None) end.
Fixpoint to_slash (u : bytes) : bytes * bytes :=
  match u with
  | [] => ([], [])
  | c :: r => if byte_eqb c SLASH then ([], u) else let '(a, z) := to_slash r in (c :: a, z)
  end.
Definition has (c : byte) (u : bytes) : bool := existsb (byte_eqb c) u.

Definition parse_ref (t : bytes) : uref :=
  let '(t1, f) := cut x23 t in
  let '(t2, q) := cut x3f t1 in
  let '(s, t3) := match split_first COLON t2 with
                  | Some (s, r) => if is_nil s || has SLASH s then (None, t2) else (Some s, r)
                  | None => (None, t2) end in
  match t3 with
  | c1 :: c2 :: r => if byte_eqb c1 SLASH && byte_eqb c2 SLASH
                     then let '(a, p) := to_slash r in mkRef s (Some a) p q f else mkRef s None t3 q f
  | _ => mkRef s None t3 q f
  end.

Definition pre (l : bytes) (o : option bytes) : bytes := match o with Some x => l ++ x | None => [] end.
Definition print_ref (u : uref) : bytes :=
  match u_sch u with Some s => s ++ [COLON] | None => [] end ++ pre [SLASH; SLASH] (u_auth u) ++ u_path u ++
  pre [x3f] (u_qry u) ++ pre [x23] (u_frag u).

(** Nothing is lost in the components: every octet string is one. *)
Lemma cut_join sep u a o : cut sep u = (a, o) -> u = a ++ pre [sep] o.
Proof.
  unfold cut. destruct (split_first sep u) as [[l r]|] eqn:E; intros H; injection H as <- <-; [exact (split_first_spec _ _ _ _ E)|].
  symmetry. apply app_nil_r.
Qed.
Lemma to_slash_join u a p : to_slash u = (a, p) -> u = a ++ p /\ ~ In SLASH a /\ (p = [] \/ exists r, p = SLASH :: r).
Proof.
  revert a p. induction u as [|c u IH]; cbn [to_slash]; intros a p H; [injection H as <- <-; auto|].
  destruct (byte_eqb c SLASH) eqn:E; [injection H as <- <-; apply byte_eqb_eq in E; subst; repeat split; [tauto|right; eauto]|].
  destruct (to_slash u) as [a' p']. injection H as <- <-. destruct (IH _ _ eq_refl) as (-> & N & P).
  repeat split; [|exact P]. intros [X|X]; [subst; discriminate E|exact (N X)].
Qed.

Theorem print_parse t : print_ref (parse_ref t) = t.
Proof.
  unfold parse_ref. destruct (cut x23 t) as [t1 f] eqn:E1. destruct (cut x3f t1) as [t2 q] eqn:E2.
  apply cut_join in E1, E2. subst t t1.
  destruct (match split_first COLON t2 with Some _ => _ | None => _ end) as [s t3] eqn:E3.
  assert (S : t2 = match s with Some s => s ++ [COLON] | None => [] end ++ t3).
  { destruct (split_first COLON t2) as [[a r]|] eqn:E; [|injection E3 as <- <-; reflexivity].
    destruct (is_nil a || has SLASH a); injection E3 as <- <-; [reflexivity|]. rewrite (split_first_spec _ _ _ _ E), <- app_assoc. reflexivity. }
  subst t2. unfold print_ref. destruct t3 as [|c1 [|c2 r]]; cbn [u_sch u_auth u_path u_qry u_frag pre List.app];
    try (rewrite <- ?app_assoc; reflexivity).
  destruct (byte_eqb c1 SLASH && byte_eqb c2 SLASH) eqn:E.
  - apply andb_true_iff in E as [X Y]. apply byte_eqb_eq in X, Y. subst c1 c2. destruct (to_slash r) as [a p] eqn:T.
    apply to_slash_join in T as (-> & _). cbn [u_sch u_auth u_path u_qry u_frag pre]. rewrite <- ?app_assoc. cbn [List.app]. rewrite <- ?app_assoc. reflexivity.
  - cbn [u_sch u_auth u_path u_qry u_frag pre]. rewrite <- ?app_assoc. reflexivity.
Qed.

(** ** Dot segments (§5.2.4) *)
Fixpoint strip (p u : bytes) : option bytes :=
  match p, u with
  | [], _ => Some u
  | a :: p', c :: u' => if byte_eqb a c then strip p' u' else None
  | _, [] => None
  end.

(** The loop of §5.2.4, with its letters.  [out] is the output buffer, last
    segment first; [n] bounds the steps, each of which shortens [i]. *)
Fixpoint rds (n : nat) (i : bytes) (out : list bytes) : list bytes :=
  match n with
  | 0 => out
  | S n =>
      match i with
      | [] => out
      | c :: r =>
          match strip (B "../") i, strip (B "./") i, strip (B "/./") i, strip (B "/../") i with
          | Some r, _, _, _ | None, Some r, _, _ => rds n r out                      (* A *)
          | None, None, Some r, _ => rds n (SLASH :: r) out                          (* B *)
          | None, None, None, Some r => rds n (SLASH :: r) (tl out)                  (* C *)
          | None, None, None, None =>
              if bytes_eqb i (B "/.") then rds n [SLASH] out                          (* B *)
              else if bytes_eqb i (B "/..") then rds n [SLASH] (tl out)               (* C *)
              else if bytes_eqb i (B ".") || bytes_eqb i (B "..") then out             (* D *)
              else let '(s, z) := to_slash r in rds n z ((c :: s) :: out)            (* E *)
          end
      end
  end.
Definition remove_dots (p : bytes) : bytes := concat (rev (rds (S (length p)) p [])).

Definition Clean (c : bytes) : Prop :=
  c <> B "." /\ c <> B ".." /\ c <> B "/." /\ c <> B "/.." /\ ~ In SLASH (tl c) /\ c <> [].
Definition Slashed (c : bytes) : Prop := exists s, c = SLASH :: s.

Lemma strip_app p u r : strip p u = Some r <-> u = p ++ r.
Proof.
  revert u. induction p as [|a p IH]; intros u; cbn; [split; congruence|]. destruct u as [|c u]; [split; discriminate|].
  destruct (byte_eqb a c) eqn:E; [apply byte_eqb_eq in E; subst; rewrite IH; split; congruence|].
  split; [discriminate|]. intros H. injection H as -> _. rewrite (proj2 (byte_eqb_eq a a) eq_refl) in E. discriminate E.
Qed.
Lemma strip_none p u : strip p u = None -> forall r, u <> p ++ r.
Proof. intros H r E. apply strip_app in E. congruence. Qed.
Lemma beq_false u v : bytes_eqb u v = false -> u <> v.
Proof. intros H E. apply bytes_eqb_eq in E. congruence. Qed.

Lemma tl_forall {A} (P : A -> Prop) l : Forall P l -> Forall P (tl l).
Proof. intros H. destruct H; [constructor|assumption]. Qed.

(** One step of case E pushes a segment that is no dot segment. *)
Lemma clean_seg c r s z : to_slash r = (s, z) ->
  strip (B "../") (c :: r) = None -> strip (B "./") (c :: r) = None -> strip (B "/./") (c :: r) = None -> strip (B "/../") (c :: r) = None ->
  bytes_eqb (c :: r) (B "/.") = false -> bytes_eqb (c :: r) (B "/..") = false ->
  bytes_eqb (c :: r) (B ".") || bytes_eqb (c :: r) (B "..") = false -> Clean (c :: s).
Proof.
  intros T A1 A2 B1 C1 B2 C2 D. apply orb_false_iff in D as [D1 D2]. apply beq_false in B2, C2, D1, D2.
  apply to_slash_join in T as (-> & N & Z).
  assert (K : forall w, c :: s = w -> c :: s ++ z <> w -> (forall t, c :: s ++ z <> (w ++ [SLASH]) ++ t) -> False).
  { intros w E X Y. destruct Z as [->|(t & ->)]; [apply X; rewrite app_nil_r; exact E|].
    apply (Y t). rewrite <- app_assoc, <- E. reflexivity. }
  repeat split; try exact N; try discriminate; intros E.
  - exact (K _ E D1 (strip_none _ _ A2)).
  - exact (K _ E D2 (strip_none _ _ A1)).
  - exact (K _ E B2 (strip_none _ _ B1)).
  - exact (K _ E C2 (strip_none _ _ C1)).
Qed.

Lemma rds_clean n : forall i out, Forall Clean out -> Forall Clean (rds n i out).
Proof.
  induction n as [|n IH]; intros i out H; [exact H|]. cbn [rds]. destruct i as [|c r]; [exact H|].
  destruct (strip (B "../") (c :: r)) eqn:A1; [auto|]. destruct (strip (B "./") (c :: r)) eqn:A2; [auto|].
  destruct (strip (B "/./") (c :: r)) eqn:B1; [auto|]. destruct (strip (B "/../") (c :: r)) eqn:C1; [apply IH, tl_forall; exact H|].
  destruct (bytes_eqb (c :: r) (B "/.")) eqn:B2; [auto|]. destruct (bytes_eqb (c :: r) (B "/..")) eqn:C2; [apply IH, tl_forall; exact H|].
  destruct (bytes_eqb (c :: r) (B ".") || bytes_eqb (c :: r) (B "..")) eqn:D; [exact H|].
  destruct (to_slash r) as [s z] eqn:T. apply IH. constructor; [|exact H]. eapply clean_seg; eauto.
Qed.

(** §5.2.4: no "." or ".." segment is left. *)
Theorem remove_dots_clean p : exists l, remove_dots p = concat l /\ Forall Clean l.
Proof.
  exists (rev (rds (S (length p)) p [])). split; [reflexivity|]. apply Forall_rev, rds_clean. constructor.
Qed.

Definition Rooted (i : bytes) : Prop := i = [] \/ Slashed i.
Lemma rds_slashed n : forall i out, Rooted i -> Forall Slashed out -> Forall Slashed (rds n i out).
Proof.
  induction n as [|n IH]; intros i out R H; [exact H|]. cbn [rds]. destruct i as [|c r]; [exact H|].
  destruct R as [R|(r' & R)]; [discriminate R|]. injection R as -> <-.
  change (strip (B "../") (SLASH :: r)) with (@None bytes). change (strip (B "./") (SLASH :: r)) with (@None bytes). cbv iota.
  assert (S1 : forall x, Rooted (SLASH :: x)) by (intros x; right; exists x; reflexivity).
  destruct (strip (B "/./") (SLASH :: r)) eqn:B1; [auto|]. destruct (strip (B "/../") (SLASH :: r)) eqn:C1; [apply IH; [auto|apply tl_forall; exact H]|].
  destruct (bytes_eqb (SLASH :: r) (B "/.")); [auto|]. destruct (bytes_eqb (SLASH :: r) (B "/..")); [apply IH; [auto|apply tl_forall; exact H]|].
  destruct (_ || _); [exact H|]. destruct (to_slash r) as [s z] eqn:T. apply to_slash_join in T as (_ & _ & Z).
  apply IH; [exact Z|]. constructor; [exists s; reflexivity|exact H].
Qed.

Lemma concat_rooted l : Forall Slashed l -> Rooted (concat l).
Proof. intros H. destruct H as [|x l (s & ->) _]; [left; reflexivity|right; eexists; reflexivity]. Qed.

Theorem remove_dots_rooted p : Rooted p -> Rooted (remove_dots p).
Proof. intros R. apply concat_rooted, Forall_rev, rds_slashed; [exact R|constructor]. Qed.

(** An absolute path without dot segments is left alone, so doing it twice
    is doing it once. *)
Lemma to_slash_seg s z : ~ In SLASH s -> Rooted z -> to_slash (s ++ z) = (s, z).
Proof.
  intros N R. induction s as [|c s IH].
  - destruct R as [->|(r & ->)]; reflexivity.
  - cbn [List.app to_slash]. destruct (byte_eqb c SLASH) eqn:E; [apply byte_eqb_eq in E; subst; exfalso; apply N; left; reflexivity|].
    rewrite IH by (intros X; apply N; right; exact X). reflexivity.
Qed.

Lemma rds_id l : Forall (fun c => Clean c /\ Slashed c) l -> forall n out, length (concat l) < n ->
  rds n (concat l) out = rev l ++ out.
Proof.
  induction 1 as [|x l [C (s & ->)] H IH]; intros n out L; [destruct n; reflexivity|]. destruct n as [|n]; [lia|].
  cbn [concat List.app] in *. destruct C as (_ & _ & C3 & C4 & C5 & _). cbn [tl] in C5.
  assert (R : Rooted (concat l)) by (apply concat_rooted; eapply Forall_impl; [|exact H]; cbv beta; tauto).
  pose proof (to_slash_seg s _ C5 R) as T.
  assert (K : forall w x, ~ In SLASH w -> Rooted x -> s ++ concat l = w ++ x -> s = w).
  { intros w x N X E. rewrite E, (to_slash_seg w x N X) in T. congruence. }
  cbn [rds]. change (strip (B "../") (SLASH :: s ++ concat l)) with (@None bytes).
  change (strip (B "./") (SLASH :: s ++ concat l)) with (@None bytes). cbv iota.
  assert (D1 : ~ In SLASH [x2e]) by (intros [E|[]]; discriminate E).
  assert (D2 : ~ In SLASH [x2e; x2e]) by (intros [E|[E|[]]]; discriminate E).
  destruct (strip (B "/./") (SLASH :: s ++ concat l)) as [t|] eqn:E1.
  { apply strip_app in E1. injection E1 as E1. exfalso. apply C3. rewrite (K [x2e] (SLASH :: t) D1); [reflexivity|right; eexists; reflexivity|exact E1]. }
  destruct (strip (B "/../") (SLASH :: s ++ concat l)) as [t|] eqn:E2.
  { apply strip_app in E2. injection E2 as E2. exfalso. apply C4. rewrite (K [x2e; x2e] (SLASH :: t) D2); [reflexivity|right; eexists; reflexivity|exact E2]. }
  destruct (bytes_eqb (SLASH :: s ++ concat l) (B "/.")) eqn:E3.
  { apply bytes_eqb_eq in E3. injection E3 as E3. exfalso. apply C3. rewrite (K [x2e] [] D1); [reflexivity|left; reflexivity|exact E3]. }
  destruct (bytes_eqb (SLASH :: s ++ concat l) (B "/..")) eqn:E4.
  { apply bytes_eqb_eq in E4. injection E4 as E4. exfalso. apply C4. rewrite (K [x2e; x2e] [] D2); [reflexivity|left; reflexivity|exact E4]. }
  change (bytes_eqb (SLASH :: s ++ concat l) (B ".") || bytes_eqb (SLASH :: s ++ concat l) (B "..")) with false. cbv iota.
  rewrite T, IH by (cbn [List.length] in L; rewrite length_app in L; lia). cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem remove_dots_idem p : Rooted p -> remove_dots (remove_dots p) = remove_dots p.
Proof.
  intros R. unfold remove_dots at 1 3. set (l := rev (rds (S (length p)) p [])).
  assert (H : Forall (fun c => Clean c /\ Slashed c) l).
  { apply Forall_rev, Forall_and; [apply rds_clean; constructor|apply rds_slashed; [exact R|constructor]]. }
  fold (remove_dots p). change (remove_dots p) with (concat l). rewrite (rds_id l H _ []) by (apply Nat.lt_succ_diag_r).
  rewrite app_nil_r, rev_involutive. reflexivity.
Qed.

(** ** Resolution (§5.2.2, §5.2.3) *)

(** The path up to its last slash. *)
Fixpoint from_slash (u : bytes) : bytes :=
  match u with [] => [] | c :: r => if byte_eqb c SLASH then u else from_slash r end.
Definition dir (p : bytes) : bytes := rev (from_slash (rev p)).
Definition merge (base : uref) (p : bytes) : bytes :=
  match u_auth base, u_path base with Some _, [] => SLASH :: p | _, bp => dir bp ++ p end.

Definition resolve (base r : uref) : uref :=
  match u_sch r with
  | Some s => mkRef (Some s) (u_auth r) (remove_dots (u_path r)) (u_qry r) (u_frag r)
  | None =>
      match u_auth r with
      | Some a => mkRef (u_sch base) (Some a) (remove_dots (u_path r)) (u_qry r) (u_frag r)
      | None =>
          match u_path r with
          | [] => mkRef (u_sch base) (u_auth base) (u_path base)
                    match u_qry r with Some q => Some q | None => u_qry base end (u_frag r)
          | c :: _ => mkRef (u_sch base) (u_auth base)
                        (remove_dots (if byte_eqb c SLASH then u_path r else merge base (u_path r))) (u_qry r) (u_frag r)
          end
      end
  end.

Definition resolve_text (base r : bytes) : bytes := print_ref (resolve (parse_ref base) (parse_ref r)).

(** RFC 3986 §5.4.1 and §5.4.2, all of them; the last one in its strict
    form. *)
Definition rfc_base : bytes := B "http://a/b/c/d;p?q".
Example rfc3986_normal : forallb (fun '(r, t) => bytes_eqb (resolve_text rfc_base r) t)
  [(B "g:h", B "g:h"); (B "g", B "http://a/b/c/g"); (B "./g", B "http://a/b/c/g"); (B "g/", B "http://a/b/c/g/");
   (B "/g", B "http://a/g"); (B "//g", B "http://g"); (B "?y", B "http://a/b/c/d;p?y"); (B "g?y", B "http://a/b/c/g?y");
   (B "#s", B "http://a/b/c/d;p?q#s"); (B "g#s", B "http://a/b/c/g#s"); (B "g?y#s", B "http://a/b/c/g?y#s");
   (B ";x", B "http://a/b/c/;x"); (B "g;x", B "http://a/b/c/g;x"); (B "g;x?y#s", B "http://a/b/c/g;x?y#s");
   (B "", B "http://a/b/c/d;p?q"); (B ".", B "http://a/b/c/"); (B "./", B "http://a/b/c/"); (B "..", B "http://a/b/");
   (B "../", B "http://a/b/"); (B "../g", B "http://a/b/g"); (B "../..", B "http://a/"); (B "../../", B "http://a/");
   (B "../../g", B "http://a/g")] = true.
Proof. vm_compute. reflexivity. Qed.
Example rfc3986_abnormal : forallb (fun '(r, t) => bytes_eqb (resolve_text rfc_base r) t)
  [(B "../../../g", B "http://a/g"); (B "../../../../g", B "http://a/g"); (B "/./g", B "http://a/g"); (B "/../g", B "http://a/g");
   (B "g.", B "http://a/b/c/g."); (B ".g", B "http://a/b/c/.g"); (B "g..", B "http://a/b/c/g.."); (B "..g", B "http://a/b/c/..g");
   (B "./../g", B "http://a/b/g"); (B "./g/.", B "http://a/b/c/g/"); (B "g/./h", B "http://a/b/c/g/h"); (B "g/../h", B "http://a/b/c/h");
   (B "g;x=1/./y", B "http://a/b/c/g;x=1/y"); (B "g;x=1/../y", B "http://a/b/c/y");
   (B "g?y/./x", B "http://a/b/c/g?y/./x"); (B "g?y/../x", B "http://a/b/c/g?y/../x");
   (B "g#s/./x", B "http://a/b/c/g#s/./x"); (B "g#s/../x", B "http://a/b/c/g#s/../x"); (B "http:g", B "http:g")] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Well-formed components: printed and read again, they are the same *)
Definition UWf (u : uref) : Prop :=
  match u_sch u with Some s => s <> [] /\ ~ In COLON s /\ ~ In SLASH s /\ ~ In x3f s /\ ~ In x23 s | None => True end /\
  match u_auth u with Some a => ~ In SLASH a /\ ~ In x3f a /\ ~ In x23 a /\ Rooted (u_path u)
  | None => forall r, u_path u <> SLASH :: SLASH :: r end /\
  (u_sch u = None -> u_auth u = None -> forall s r, split_first COLON (u_path u) = Some (s, r) -> s = [] \/ In SLASH s) /\
  ~ In x3f (u_path u) /\ ~ In x23 (u_path u) /\ match u_qry u with Some q => ~ In x23 q | None => True end.

Lemma has_In c u : has c u = true <-> In c u.
Proof.
  unfold has. rewrite existsb_exists. split; [intros (x & I & E); apply byte_eqb_eq in E; subst; exact I|].
  intros I. exists c. split; [exact I|apply byte_eqb_eq; reflexivity].
Qed.
Lemma cut_app sep a o : ~ In sep a -> cut sep (a ++ pre [sep] o) = (a, o).
Proof.
  intros N. unfold cut. destruct o as [r|]; cbn [pre List.app]; [rewrite split_first_app by exact N; reflexivity|].
  rewrite app_nil_r. destruct (split_first sep a) as [[l r]|] eqn:E; [|reflexivity]. apply split_first_spec in E.
  exfalso. apply N. rewrite E. apply in_or_app. right. left. reflexivity.
Qed.
Lemma notin_app {A} (c : A) u v : ~ In c u -> ~ In c v -> ~ In c (u ++ v).
Proof. intros H K I. apply in_app_or in I as [I|I]; auto. Qed.

Theorem parse_print u : UWf u -> parse_ref (print_ref u) = u.
Proof.
  destruct u as [s a p q f]. unfold UWf, print_ref, parse_ref. cbn [u_sch u_auth u_path u_qry u_frag]. intros (S & A & C & P1 & P2 & Q).
  set (h := match s with Some s => s ++ [COLON] | None => [] end). set (m := pre [SLASH; SLASH] a ++ p).
  assert (H1 : ~ In x3f h /\ ~ In x23 h).
  { subst h. destruct s as [s|]; [|split; intros []]. destruct S as (_ & _ & _ & S3 & S4).
    split; apply notin_app; try assumption; intros [E|[]]; discriminate E. }
  assert (M1 : ~ In x3f m /\ ~ In x23 m).
  { subst m. destruct a as [a|]; [|split; assumption]. destruct A as (_ & A3 & A4 & _). cbn [pre].
    split; apply notin_app; try assumption; apply notin_app; try assumption; intros [E|[E|[]]]; discriminate E. }
  replace (h ++ pre [SLASH; SLASH] a ++ p ++ pre [x3f] q ++ pre [x23] f) with (((h ++ m) ++ pre [x3f] q) ++ pre [x23] f)
    by (subst m; rewrite <- !app_assoc; reflexivity).
  rewrite cut_app.
  2: { apply notin_app; [apply notin_app; tauto|]. destruct q as [q|]; cbn; [|tauto]. intros [E|E]; [discriminate E|exact (Q E)]. }
  rewrite cut_app by (apply notin_app; tauto).
  assert (E3 : (match split_first COLON (h ++ m) with
               | Some (s0, r) => if is_nil s0 || has SLASH s0 then (None, h ++ m) else (Some s0, r)
               | None => (None, h ++ m) end) = (s, m)).
  { subst h. destruct s as [s|].
    - destruct S as (S0 & S1 & S2 & _). rewrite <- app_assoc. cbn [List.app]. rewrite split_first_app by exact S1.
      destruct s as [|c s]; [congruence|]. cbn [is_nil orb]. destruct (has SLASH (c :: s)) eqn:E; [apply has_In in E; tauto|reflexivity].
    - cbn [List.app]. destruct (split_first COLON m) as [[s r]|] eqn:E; [|reflexivity].
      assert (X : s = [] \/ In SLASH s).
      { subst m. destruct a as [a|]; [|exact (C eq_refl eq_refl _ _ E)]. right. apply split_first_spec in E. cbn [pre List.app] in E.
        destruct s as [|c s]; [discriminate E|]. injection E as -> _. left. reflexivity. }
      destruct X as [->|X]; [reflexivity|]. apply has_In in X. rewrite X, orb_true_r. reflexivity. }
  cbv beta iota. match goal with |- match ?X with _ => _ end = _ => assert (E4 : X = (s, m)) by exact E3; rewrite E4; clear E3 E4 end. subst m. destruct a as [a|]; cbn [pre List.app].
  - change (byte_eqb SLASH SLASH && byte_eqb SLASH SLASH) with true. cbv iota. destruct A as (A1 & _ & _ & R).
    rewrite (to_slash_seg a p A1 R). reflexivity.
  - destruct p as [|c1 [|c2 r]]; try reflexivity. destruct (byte_eqb c1 SLASH && byte_eqb c2 SLASH) eqn:E; [|reflexivity].
    apply andb_true_iff in E as [X Y]. apply byte_eqb_eq in X, Y. subst. destruct (A r eq_refl).
Qed.

(** ** What a resolved reference is *)
Lemma resolve_scheme base r s : u_sch base = Some s -> exists s', u_sch (resolve base r) = Some s'.
Proof.
  intros H. unfold resolve. destruct (u_sch r); [eexists; reflexivity|]. destruct (u_auth r); [eexists; exact H|].
  destruct (u_path r); eexists; exact H.
Qed.

(** A reference with neither scheme nor authority stays at the origin of
    the base. *)
Theorem relative_same_origin base r : u_sch r = None -> u_auth r = None ->
  u_sch (resolve base r) = u_sch base /\ u_auth (resolve base r) = u_auth base.
Proof. intros S A. unfold resolve. rewrite S, A. destruct (u_path r); split; reflexivity. Qed.

(** Without dot segments, a reference with a scheme is what it says. *)
Theorem absolute_unchanged base r s : u_sch r = Some s -> remove_dots (u_path r) = u_path r -> resolve base r = r.
Proof. intros S D. unfold resolve. rewrite S, D. destruct r. cbn in *. subst. reflexivity. Qed.

Lemma strip_in p u r c : strip p u = Some r -> In c r -> In c u.
Proof. intros H I. apply strip_app in H. subst. apply in_or_app. right. exact I. Qed.
Lemma tl_in {A} (l : list (list A)) c : In c (concat (tl l)) -> In c (concat l).
Proof. destruct l; [auto|]. intros I. cbn. apply in_or_app. right. exact I. Qed.

Lemma rds_in n c : forall i out, In c (concat (rds n i out)) -> c = SLASH \/ In c i \/ In c (concat out).
Proof.
  induction n as [|n IH]; intros i out; [auto|]. cbn [rds]. destruct i as [|a r]; [auto|].
  destruct (strip (B "../") (a :: r)) eqn:A1; [intros H; apply IH in H as [H|[H|H]]; eauto using strip_in|].
  destruct (strip (B "./") (a :: r)) eqn:A2; [intros H; apply IH in H as [H|[H|H]]; eauto using strip_in|].
  destruct (strip (B "/./") (a :: r)) eqn:B1; [intros H; apply IH in H as [H|[[H|H]|H]]; eauto using strip_in|].
  destruct (strip (B "/../") (a :: r)) eqn:C1; [intros H; apply IH in H as [H|[[H|H]|H]]; eauto using strip_in, tl_in|].
  destruct (bytes_eqb (a :: r) (B "/.")); [intros H; apply IH in H as [H|[[H|[]]|H]]; auto|].
  destruct (bytes_eqb (a :: r) (B "/..")); [intros H; apply IH in H as [H|[[H|[]]|H]]; auto using tl_in|].
  destruct (_ || _); [auto|]. destruct (to_slash r) as [s z] eqn:T. apply to_slash_join in T as (-> & _).
  intros H. apply IH in H as [H|[H|H]]; [auto|right; left; right; apply in_or_app; auto|].
  cbn [concat] in H. apply in_app_or in H as [[H|H]|H]; [right; left; left; exact H|right; left; right; apply in_or_app; auto|auto].
Qed.
Lemma concat_rev_in {A} (l : list (list A)) c : In c (concat (rev l)) -> In c (concat l).
Proof. rewrite !in_concat. intros (x & I & J). exists x. split; [apply in_rev; exact I|exact J]. Qed.
Lemma remove_dots_in p c : In c (remove_dots p) -> c = SLASH \/ In c p.
Proof. intros H. apply concat_rev_in, rds_in in H as [H|[H|H]]; auto. destruct H. Qed.

Lemma dir_in p c : In c (dir p) -> In c p.
Proof.
  unfold dir. rewrite <- in_rev. intros H. apply in_rev. revert H. induction (rev p) as [|a u IH]; [auto|]. cbn.
  destruct (byte_eqb a SLASH); [auto|]. intros H. right. exact (IH H).
Qed.
Lemma from_slash_last u : Slashed u -> forall v, exists w, from_slash (v ++ u) = w ++ u.
Proof.
  intros (r & ->) v. induction v as [|a v IH]; [exists []; reflexivity|]. cbn [List.app from_slash].
  destruct (byte_eqb a SLASH); [exists (a :: v); reflexivity|exact IH].
Qed.
Lemma dir_rooted p : Slashed p -> Slashed (dir p).
Proof.
  intros (r & ->). unfold dir. cbn [rev]. destruct (from_slash_last [SLASH] (ex_intro _ [] eq_refl) (rev r)) as (w & E).
  rewrite E, rev_app_distr. eexists. reflexivity.
Qed.

(** The target of a redirect from an http URI that names an authority is
    well-formed, so its text means these components again. *)
Theorem resolve_wf base r : UWf base -> UWf r -> u_sch base <> None -> u_auth (resolve base r) <> None -> UWf (resolve base r).
Proof.
  intros (Bs & Ba & _ & Bp1 & Bp2 & Bq) (Rs & Ra & _ & Rp1 & Rp2 & Rq) NS NA.
  assert (RD : forall p c, c <> SLASH -> ~ In c p -> ~ In c (remove_dots p)).
  { intros p c N H I. apply remove_dots_in in I as [I|I]; auto. }
  unfold resolve in *. destruct (u_sch r) as [s|] eqn:S.
  { cbn [u_auth] in NA. destruct (u_auth r) as [a|] eqn:A; [|congruence]. unfold UWf. cbn [u_sch u_auth u_path u_qry].
    destruct Ra as (A1 & A2 & A3 & A4). repeat split; try tauto; try discriminate; try (apply RD; [discriminate|assumption]).
    apply remove_dots_rooted. exact A4. }
  destruct (u_auth r) as [a|] eqn:A.
  { unfold UWf. cbn [u_sch u_auth u_path u_qry]. destruct Ra as (A1 & A2 & A3 & A4). split; [exact Bs|].
    split; [repeat split; try assumption; apply remove_dots_rooted; exact A4|]. split; [intros X; congruence|].
    split; [apply RD; [discriminate|exact Rp1]|]. split; [apply RD; [discriminate|exact Rp2]|exact Rq]. }
  destruct (u_path r) as [|c p] eqn:P.
  { cbn [u_auth] in NA. unfold UWf. cbn [u_sch u_auth u_path u_qry]. split; [exact Bs|]. split; [exact Ba|].
    split; [intros X; congruence|]. split; [exact Bp1|]. split; [exact Bp2|]. destruct (u_qry r); [exact Rq|exact Bq]. }
  cbn [u_auth] in NA. unfold UWf. cbn [u_sch u_auth u_path u_qry]. destruct (u_auth base) as [a|] eqn:BA; [|congruence].
  destruct Ba as (A1 & A2 & A3 & A4).
  set (p' := if byte_eqb c SLASH then c :: p else merge base (c :: p)).
  assert (K : Rooted p' /\ forall x, x <> SLASH -> ~ In x (c :: p) -> ~ In x (u_path base) -> ~ In x p').
  { subst p'. destruct (byte_eqb c SLASH) eqn:E; [apply byte_eqb_eq in E; subst; split; [right; eexists; reflexivity|auto]|].
    unfold merge. rewrite BA. destruct (u_path base) as [|b0 bp] eqn:BP.
    - split; [right; eexists; reflexivity|]. intros x N H _ [I|I]; [congruence|exact (H I)].
    - split.
      + destruct A4 as [A4|A4]; [discriminate A4|]. destruct (dir_rooted _ A4) as (w & ->). right. eexists. reflexivity.
      + intros x N H H'. apply notin_app; [intros I; apply dir_in in I; exact (H' I)|exact H]. }
  destruct K as [K1 K2]. split; [exact Bs|]. split; [repeat split; try assumption; apply remove_dots_rooted; exact K1|].
  split; [intros X; congruence|]. split; [apply RD, K2; auto; discriminate|]. split; [apply RD, K2; auto; discriminate|exact Rq].
Qed.

(** ** Location (§10.2.2) *)

(** The URI a redirect leads to: resolved, and with the fragment of the
    reference that made the request, unless Location brings its own. *)
Definition redirect_to (orig loc : uref) : uref :=
  let t := resolve orig loc in
  mkRef (u_sch t) (u_auth t) (u_path t) (u_qry t) match u_frag loc with Some f => Some f | None => u_frag orig end.

(** For 201 the value names the created resource; nothing is inherited. *)
Definition created_at (orig loc : uref) : uref := resolve orig loc.

Theorem redirect_fragment orig loc :
  (forall f, u_frag loc = Some f -> u_frag (redirect_to orig loc) = Some f) /\
  (u_frag loc = None -> u_frag (redirect_to orig loc) = u_frag orig).
Proof. unfold redirect_to. cbn [u_frag]. split; [intros f ->; reflexivity|intros ->; reflexivity]. Qed.

Theorem created_no_fragment orig loc : u_frag (created_at orig loc) = u_frag loc.
Proof. unfold created_at, resolve. destruct (u_sch loc), (u_auth loc), (u_path loc); reflexivity. Qed.

(** The fragment never reaches a server: the target is the same whether it
    was inherited or not. *)
Theorem redirect_same_target orig loc : let t := redirect_to orig loc in let c := created_at orig loc in
  u_sch t = u_sch c /\ u_auth t = u_auth c /\ u_path t = u_path c /\ u_qry t = u_qry c.
Proof. cbv zeta. auto. Qed.

(** The two examples of §10.2.2. *)
Example rfc9110_location :
  print_ref (redirect_to (parse_ref (B "http://www.example.org/~tim")) (parse_ref (B "/People.html#tim"))) =
    B "http://www.example.org/People.html#tim" /\
  print_ref (redirect_to (parse_ref (B "http://www.example.org/index.html#larry")) (parse_ref (B "http://www.example.net/index.html"))) =
    B "http://www.example.net/index.html#larry".
Proof. split; vm_compute; reflexivity. Qed.
