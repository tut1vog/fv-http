(** * What finite observation cannot establish (AA08, Theorem A).

    Generic part: if the input space always has a fresh input outside any
    finite list, and the observation space has at least two values, then
    for every implementation and every finite probe list there is another
    implementation that agrees on every probe and differs elsewhere
    ([finite_observation_insufficient]).  Consequently a certifier that
    decides a safety property from the observations of a fixed probe list,
    and is sound for all implementations, never certifies anything when
    the property can be broken at a fresh input
    ([sound_certifier_silent]).

    HTTP part: the back-end safety property of the composition theorems
    ([Refine.gamma W], i.e. [Expect.faithful_close_on W]) is such a
    property for every non-empty write class [W]
    ([refutable_gamma_fresh]), so no finite black-box observation of a
    back end proves it ([backend_certifier_silent]).  This is why
    [Candidates.Represents] stays an explicit, trusted premise of
    closed-source modelling: inference narrows the profile *given*
    representability; it cannot establish representability. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd Expect Refine.
Import ListNotations.

Section Generic.

Variables X O : Type.
Variable eqX : forall a b : X, {a = b} + {a <> b}.

(** The implementation after one point is redefined. *)
Definition update (g : X -> O) (x0 : X) (o : O) : X -> O :=
  fun x => if eqX x x0 then o else g x.

Lemma update_other g x0 o x : x <> x0 -> update g x0 o x = g x.
Proof. intros H. unfold update. destruct (eqX x x0); [contradiction|reflexivity]. Qed.

Lemma update_here g x0 o : update g x0 o x0 = o.
Proof. unfold update. destruct (eqX x0 x0); [reflexivity|contradiction]. Qed.

(** What a probe list shows of an implementation. *)
Definition observe (g : X -> O) (xs : list X) : list (X * O) := map (fun x => (x, g x)) xs.

Lemma observe_update g xs x0 o : ~ In x0 xs -> observe (update g x0 o) xs = observe g xs.
Proof.
  intros Hn. unfold observe. apply map_ext_in. intros x Hx.
  rewrite update_other; [reflexivity|]. intros ->. contradiction.
Qed.

(** Theorem A. *)
Theorem finite_observation_insufficient
  (fresh : forall xs : list X, exists x, ~ In x xs)
  (two : forall o : O, exists o', o' <> o) :
  forall (g : X -> O) (xs : list X),
    exists g', observe g' xs = observe g xs /\ exists x, ~ In x xs /\ g' x <> g x.
Proof.
  intros g xs. destruct (fresh xs) as [x0 Hx0]. destruct (two (g x0)) as [o Ho].
  exists (update g x0 o). split; [apply observe_update, Hx0|].
  exists x0. split; [exact Hx0|]. rewrite update_here. exact Ho.
Qed.

(** A property that can be broken at a point outside any finite list. *)
Definition RefutableFresh (SI : (X -> O) -> Prop) : Prop :=
  forall g xs, exists x0 o, ~ In x0 xs /\ ~ SI (update g x0 o).

(** A certifier sees only the observations of a fixed probe list; it is
    sound if it says yes only for implementations that have the property.
    Such a certifier says no to every implementation. *)
Theorem sound_certifier_silent (SI : (X -> O) -> Prop) (xs : list X)
  (cert : list (X * O) -> bool) :
  RefutableFresh SI ->
  (forall g, cert (observe g xs) = true -> SI g) ->
  forall g, cert (observe g xs) = false.
Proof.
  intros Hr Hs g. destruct (cert (observe g xs)) eqn:E; [|reflexivity].
  exfalso. destruct (Hr g xs) as (x0 & o & Hn & Hns). apply Hns, Hs.
  rewrite observe_update; assumption.
Qed.

(** ** Adaptive probing

    The same holds when each probe may depend on the answers so far: a
    strategy picks the next input from the history.  Redefining the
    implementation at an input the strategy never asked about leaves the
    whole history unchanged ([run_update]). *)
Fixpoint run (strat : list (X * O) -> X) (n : nat) (g : X -> O) : list (X * O) :=
  match n with
  | 0 => []
  | S m => let h := run strat m g in h ++ [(strat h, g (strat h))]
  end.

Lemma run_update strat n g x0 o :
  ~ In x0 (map fst (run strat n g)) -> run strat n (update g x0 o) = run strat n g.
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [run]. intros Hn.
  rewrite map_app, in_app_iff in Hn.
  rewrite IH by (intros Hi; apply Hn; left; exact Hi).
  rewrite update_other; [reflexivity|]. intros E. apply Hn. right. left. exact E.
Qed.

Theorem adaptive_certifier_silent (SI : (X -> O) -> Prop) strat n
  (cert : list (X * O) -> bool) :
  RefutableFresh SI ->
  (forall g, cert (run strat n g) = true -> SI g) ->
  forall g, cert (run strat n g) = false.
Proof.
  intros Hr Hs g. destruct (cert (run strat n g)) eqn:E; [|reflexivity].
  exfalso. destruct (Hr g (map fst (run strat n g))) as (x0 & o & Hn & Hns).
  apply Hns, Hs. rewrite run_update; assumption.
Qed.

End Generic.

Arguments update {X O} eqX g x0 o x.
Arguments observe {X O} g xs.
Arguments run {X O} strat n g.

(** ** HTTP back ends *)

Definition bytes_dec : forall a b : bytes, {a = b} + {a <> b} :=
  list_eq_dec Byte.byte_eq_dec.

(** Byte strings: a string longer than every probe is fresh. *)
Definition maxlen (xs : list bytes) : nat := fold_right (fun x n => Nat.max (length x) n) 0 xs.

Lemma maxlen_ge xs x : In x xs -> length x <= maxlen xs.
Proof.
  induction xs as [|a xs IH]; [intros []|].
  change (maxlen (a :: xs)) with (Nat.max (length a) (maxlen xs)).
  intros [<-|H]; [lia|]. specialize (IH H). lia.
Qed.

Lemma long_fresh xs x : maxlen xs < length x -> ~ In x xs.
Proof. intros Hl Hin. apply maxlen_ge in Hin. lia. Qed.

Lemma bytes_fresh xs : exists x : bytes, ~ In x xs.
Proof. exists (repeat x41 (S (maxlen xs))). apply long_fresh. rewrite repeat_length. lia. Qed.

Lemma bview_two (o : option (bytes * bytes * bytes * bytes)) : exists o', o' <> o.
Proof. destruct o; [exists None|exists (Some ([], [], [], []))]; discriminate. Qed.

(** Theorem A for back ends: every back end has a twin that no finite
    probe list tells apart from it. *)
Corollary backend_insufficient (be : backend) (xs : list bytes) :
  exists be', observe be' xs = observe be xs /\ exists x, ~ In x xs /\ be' x <> be x.
Proof. apply (@finite_observation_insufficient _ _ bytes_dec); [exact bytes_fresh|exact bview_two]. Qed.

Lemma app_neq_self (u : bytes) b : u ++ [b] <> u.
Proof. intros H. apply (f_equal (@length byte)) in H. rewrite length_app in H. cbn in H. lia. Qed.

(** The back-end safety property of the composition theorems can be
    broken at a fresh input, for every non-empty write class: answer the
    forwarded bytes of one write, followed by a long tail, with a wrong
    method. *)
Theorem refutable_gamma_fresh (W : qwrite -> Prop) (w0 : qwrite) :
  W w0 -> RefutableFresh _ _ bytes_dec (gamma W).
Proof.
  intros Hw be xs.
  set (y := repeat x41 (S (maxlen xs))).
  exists (qw_bytes w0 ++ y), (Some (qw_m w0 ++ [x41], [], [], [])). split.
  - apply long_fresh. rewrite length_app. unfold y. rewrite repeat_length. lia.
  - intros [_ Hf]. specialize (Hf w0 y Hw).
    rewrite update_here in Hf. destruct Hf as [Hm _]. exact (app_neq_self _ _ Hm).
Qed.

(** No sound certifier of [gamma W] from finitely many black-box
    observations ever certifies a back end. *)
Corollary backend_certifier_silent (W : qwrite -> Prop) (w0 : qwrite) (xs : list bytes)
  (cert : list (bytes * option (bytes * bytes * bytes * bytes)) -> bool) :
  W w0 ->
  (forall be : backend, cert (observe be xs) = true -> gamma W be) ->
  forall be : backend, cert (observe be xs) = false.
Proof.
  intros Hw Hs. apply (@sound_certifier_silent _ _ bytes_dec (gamma W) xs cert); [|exact Hs].
  apply (refutable_gamma_fresh W w0 Hw).
Qed.

(** Adaptive black-box probing of a back end certifies nothing either. *)
Corollary adaptive_backend_certifier_silent (W : qwrite -> Prop) (w0 : qwrite) strat n
  (cert : list (bytes * option (bytes * bytes * bytes * bytes)) -> bool) :
  W w0 ->
  (forall be : backend, cert (run strat n be) = true -> gamma W be) ->
  forall be : backend, cert (run strat n be) = false.
Proof.
  intros Hw Hs. apply (@adaptive_certifier_silent _ _ bytes_dec (gamma W) strat n cert); [|exact Hs].
  apply (refutable_gamma_fresh W w0 Hw).
Qed.
