(** * DELTA07: facts of communication

    What a role model tells of its execution to somebody outside: which
    messages it read and wrote, where each begins and ends in its direction
    of its connection, which response answers which request, which message
    was made from which, what became of the octets of a body, and what
    became of the connection.  Places are octet counts from the start of
    that direction of that connection.

    - A fact names a connection of the *role* ([Down], [Up k]), and a message
      by its direction and its number there.  Two roles that share a
      connection each speak of it by their own name; [at_role] puts the name
      of the role in front.  Nothing here says that they agree on it.
    - A fact is about what the role did.  That a peer read the same message
      in the same octets, or that an execution is safe, is not a fact, and
      no constructor says it.
    - [Grows]: a projection of a model must only grow along its steps.  A
      fact is about the past.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

(** The connection to the client, or the one with this number to a server. *)
Inductive conn := Down | Up (k : nat).
Inductive dir := Into | Outof.             (* read by the role, written by it *)
Inductive kind := Interim | Final.
(** What was done with octets of a body. *)
Inductive use := Taken | Dropped | Unparsed.
Record msg := Msg { m_conn : conn; m_dir : dir; m_no : nat }.

Inductive fact :=
| Begins (m : msg) (a : nat)               (* the message begins at this place *)
| Ends (m : msg) (b : nat)                 (* and ends at this one: the role treats it as whole *)
| IsKind (m : msg) (k : kind)              (* of a response *)
| Passed (c : conn) (d : dir) (n : nat)    (* so many octets went over the interface *)
| Answers (r q : msg)                      (* response [r] is for request [q]: on one connection *)
| MadeFrom (o i : msg)                     (* [o] was made from [i], on another connection *)
| OwnMade (o : msg)                        (* a response that the role made itself *)
| Used (q : msg) (u : use) (a b : nat)     (* octets of the body of [q] *)
| GoesOn (c : conn) (n : nat)              (* the connection was kept behind transaction [n] *)
| Shut (c : conn).                         (* it was closed by the role *)

Definition Grows {S : Type} (step : S -> S -> Prop) (says : S -> fact -> Prop) : Prop := forall s s' f, step s s' -> says s f -> says s' f.

(** An instance of a role in a system. *)
Definition at_role {S : Type} (name : nat) (says : S -> fact -> Prop) (s : S) (x : nat * fact) : Prop := fst x = name /\ says s (snd x).

(** Lists that are only added to. *)
Definition More {T : Type} (l l' : list T) : Prop := exists x, l' = l ++ x.
Lemma more_refl {T : Type} (l : list T) : More l l. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma more_app {T : Type} (l x : list T) : More l (l ++ x). Proof. exists x. reflexivity. Qed.
Lemma more_trans {T : Type} (a b c : list T) : More a b -> More b c -> More a c. Proof. intros (x & ->) (y & ->). exists (x ++ y). symmetry. apply app_assoc. Qed.
Lemma more_nth {T : Type} (l l' : list T) n x : More l l' -> nth_error l n = Some x -> nth_error l' n = Some x.
Proof. intros (y & ->) E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma more_in {T : Type} (l l' : list T) x : More l l' -> In x l -> In x l'.
Proof. intros (y & ->) E. apply in_or_app. auto. Qed.
Lemma more_len {T : Type} (l l' : list T) : More l l' -> length l <= length l'.
Proof. intros (y & ->). rewrite length_app. lia. Qed.
