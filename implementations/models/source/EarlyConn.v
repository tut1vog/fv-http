(** * DELTA-IV (B1): one connection between a proxy and a source, with early responses

    A source may respond before it has read the whole request.  This file
    says what each side does, and nothing of whether it is right.

    - A request is a row of pieces, a response a row of items, one for each
      octet: the place of an octet in the stream is its index, and a part of
      a message is an interval.  A piece has the number of its request on
      this connection.  An item has the number of the request that it was
      made for, or none ([i_cause]).
    - A side is the set of its own histories ([sev], [pev]).  For the proxy an
      item arrives ([Come]) and is used later, as a part of the response to
      request j ([Got]).  The cause is not on the wire, so it is in neither.
    - [joint]: the two together.  What was put arrives later, or never.

    [right] is the property that we study: what the proxy uses as a response
    to request j was made for request j.  No side has it as a condition.

    That the source finds the ends of the requests where the proxy has put
    them is taken here: a piece keeps its number.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** What is on the wire *)
(** [Early]: the head is not complete.  [Headed]: it is, and more is to come.
    [Last]: the end of the request.  A request without a body has no [Headed]. *)
Inductive stage := Early | Headed | Last.
Record piece := Piece { p_no : nat; p_at : stage }.
(** [Inter]: an interim response.  [Part]: some of a final one.  [Fin]: its end. *)
Inductive kind := Inter | Part | Fin.
Record item := Item { i_cause : option nat; i_kind : kind }.
Inductive sev := Take (p : piece) | Emit (i : item) | Shut.
Inductive pev := Put (p : piece) | Come (k : kind) | Got (j : nat) (k : kind) | Leave.

Definition takes (h : list sev) : list piece := flat_map (fun e => match e with Take p => [p] | _ => [] end) h.
Definition emits (h : list sev) : list item := flat_map (fun e => match e with Emit i => [i] | _ => [] end) h.
Definition puts (h : list pev) : list piece := flat_map (fun e => match e with Put p => [p] | _ => [] end) h.
Definition comes (h : list pev) : list kind := flat_map (fun e => match e with Come k => [k] | _ => [] end) h.
Definition gots (h : list pev) : list kind := flat_map (fun e => match e with Got _ k => [k] | _ => [] end) h.
Definition claims (h : list pev) : list nat := flat_map (fun e => match e with Got j _ => [j] | _ => [] end) h.
Definition is_fin (k : kind) : bool := match k with Fin => true | _ => false end.
(** The number of final responses that are complete. *)
Definition fins (l : list kind) : nat := length (filter is_fin l).

(** ** The two together *)
Definition source := list sev -> Prop.
Definition proxy := list pev -> Prop.
Section JOINT.
Variables (P : proxy) (S : source).
Inductive joint : list pev -> list sev -> Prop :=
| J0 : joint [] []
| JPut ph sh p : joint ph sh -> P (ph ++ [Put p]) -> joint (ph ++ [Put p]) sh
| JCome ph sh i : joint ph sh -> P (ph ++ [Come (i_kind i)]) -> nth_error (emits sh) (length (comes ph)) = Some i -> joint (ph ++ [Come (i_kind i)]) sh
| JGot ph sh j k : joint ph sh -> P (ph ++ [Got j k]) -> nth_error (comes ph) (length (gots ph)) = Some k -> joint (ph ++ [Got j k]) sh
| JLeave ph sh : joint ph sh -> P (ph ++ [Leave]) -> joint (ph ++ [Leave]) sh
| JTake ph sh p : joint ph sh -> S (sh ++ [Take p]) -> nth_error (puts ph) (length (takes sh)) = Some p -> joint ph (sh ++ [Take p])
| JEmit ph sh i : joint ph sh -> S (sh ++ [Emit i]) -> joint ph (sh ++ [Emit i])
| JShut ph sh : joint ph sh -> S (sh ++ [Shut]) -> joint ph (sh ++ [Shut]).
End JOINT.

(** ** The property *)
Definition right (ph : list pev) (sh : list sev) : Prop :=
  forall m j, nth_error (claims ph) m = Some j -> exists i, nth_error (emits sh) m = Some i /\ i_cause i = Some j.

(** ** What a proxy may promise: each speaks of its own history only *)
(** The pieces go out request by request. *)
Inductive row : list piece -> Prop :=
| Row0 : row []
| RowFirst g : row [Piece 0 g]
| RowMore l n g g' : row (l ++ [Piece n g]) -> g <> Last -> (g = Headed -> g' <> Early) -> row ((l ++ [Piece n g]) ++ [Piece n g'])
| RowNext l n g' : row (l ++ [Piece n Last]) -> row ((l ++ [Piece n Last]) ++ [Piece (S n) g']).
(** A request is begun when all before it have their final response. *)
Definition in_turn (P : proxy) : Prop := forall h p, P (h ++ [Put p]) -> p_no p <= fins (gots h).
(** The responses are told apart by their order (RFC 9112, 9.2). *)
Definition by_order (P : proxy) : Prop := forall h j k, P (h ++ [Got j k]) -> j = fins (gots h).
(** A response is used only for a request that was begun. *)
Definition awaits (P : proxy) : Prop := forall h j k, P (h ++ [Got j k]) -> exists p, In p (puts h) /\ p_no p = j.
Record orderly (P : proxy) : Prop := mkOrderly {
  or_cut : forall h e, P (h ++ [e]) -> h = [] \/ P h;
  or_row : forall h, P h -> row (puts h);
  or_turn : in_turn P;
  or_order : by_order P;
  or_wait : awaits P }.
(** No request follows, on this connection, one that had a body. *)
Definition bare (P : proxy) : Prop := forall h p n, P (h ++ [Put p]) -> p_no p = S n -> ~ In (Piece n Headed) (puts h).
Definition bare_on (h : list pev) : Prop := forall n p, In p (puts h) -> p_no p = S n -> ~ In (Piece n Headed) (puts h).

(** ** What a source may promise: each speaks of its own history only *)
(** An item is made for a request of which something was read. *)
Definition begun (h : list sev) (i : item) : Prop := exists p, In p (takes h) /\ i_cause i = Some (p_no p).
Definition ended (h : list sev) (n : nat) : Prop := In (Item (Some n) Fin) (emits h).
(** One request, one final response, and nothing for it after that. *)
Definition once (h : list sev) (i : item) : Prop := forall n, i_cause i = Some n -> ~ ended h n.
(** The weak form: something more for a request that has its response is
    made only while its body has not been read to the end. *)
Definition late (h : list sev) (i : item) : Prop := forall n, i_cause i = Some n -> ended h n -> In (Piece n Headed) (takes h) /\ ~ In (Piece n Last) (takes h).
(** A proxy that waits for its turn makes requests come like this. *)
Definition spaced (h : list sev) : Prop := row (takes h) /\ forall a b p, h = a ++ Take p :: b -> forall n, n < p_no p -> ended a n.
(** [Q] holds of each item that the source gives, when the requests come in turn. *)
Definition gives (Q : list sev -> item -> Prop) (S : source) : Prop := forall h i, S (h ++ [Emit i]) -> spaced h -> Q h i.
