(** * HF-III-A, which request a response answers (HF99; RFC 9112 §9.2, §6.3, RFC 9110 §15.2)

    A response has no name for its request: the order on the connection is
    all there is.  [Answers ro e k os x l n]: a client whose outstanding
    requests are [os], in the order sent, the first of them the [k]-th of
    the connection, has read [l] from [x], each response with the number
    of its request, and stands at [n].

    The method of the owner decides how a response is framed, so the
    owner is known before the response is read, not after.

    - [owner_spec]: the owner is computed: as many final responses as were
      read before it;
    - [no_owner]: without an outstanding request nothing is a response;
    - [answers_exchange]: for one request this is [Response.Exchange]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response Server HFContext HFOctets HFServerRead HFClientRead.
Import ListNotations.

(** The final response to [q]; an unexpected 101 is one to pass over
    ([Response.interim_up]). *)
Definition is_final (q : request) (r : response) : bool := negb (interim_up (offers_upgrade q) (rsp_status r)).

Inductive Answers (ro : rrole) (e : ending) : nat -> list request -> bytes -> list (nat * response) -> list request * cnext -> Prop :=
| A_here k os x : Answers ro e k os x [] (os, CNext x)
| A_interim k q os x r x1 c l n : ClientSays ro e (req_method q) x (CRead r x1 c) -> is_final q r = false ->
    Answers ro e k (q :: os) x1 l n -> Answers ro e k (q :: os) x ((k, r) :: l) n
| A_final k q os x r x1 l n : ClientSays ro e (req_method q) x (CRead r x1 CKeep) -> is_final q r = true ->
    Answers ro e (S k) os x1 l n -> Answers ro e k (q :: os) x ((k, r) :: l) n
| A_last k q os x r x1 c n : ClientSays ro e (req_method q) x (CRead r x1 c) -> is_final q r = true -> c <> CKeep ->
    ClientThen (req_method q) x (CRead r x1 c) n -> Answers ro e k (q :: os) x [(k, r)] (os, n).

(** ** Deliverable 5 *)

(** How many of the requests are answered in full by [l]. *)
Fixpoint finals (k : nat) (os : list request) (l : list (nat * response)) : nat :=
  match l with
  | [] => 0
  | (_, r) :: l' => match nth_error os k with Some q => if is_final q r then S (finals (S k) os l') else finals k os l' | None => 0 end
  end.

Lemma answers_owner ro e k os x l n : Answers ro e k os x l n -> forall all, skipn k all = os -> forall i j r, nth_error l i = Some (j, r) ->
  j = k + finals k all (firstn i l) /\ exists q, nth_error all j = Some q.
Proof.
  induction 1 as [k os x|k q os x r x1 c l n R F _ IH|k q os x r x1 l n R F _ IH|k q os x r x1 c n R F C T]; intros all S0 i j r0 E.
  - destruct i; discriminate E.
  - assert (Q : nth_error all k = Some q) by (rewrite <- (Nat.add_0_r k), <- nth_error_skipn, S0; reflexivity).
    destruct i as [|i]; [injection E as <- <-; cbn; split; [lia|eauto]|]. cbn [firstn finals]. rewrite Q, F. exact (IH all S0 i j r0 E).
  - assert (Q : nth_error all k = Some q) by (rewrite <- (Nat.add_0_r k), <- nth_error_skipn, S0; reflexivity).
    destruct i as [|i]; [injection E as <- <-; cbn; split; [lia|eauto]|]. cbn [firstn finals]. rewrite Q, F.
    assert (S1 : skipn (S k) all = os) by (replace (S k) with (1 + k) by lia; rewrite <- skipn_skipn, S0; reflexivity).
    destruct (IH all S1 i j r0 E) as [-> X]. split; [lia|exact X].
  - assert (Q : nth_error all k = Some q) by (rewrite <- (Nat.add_0_r k), <- nth_error_skipn, S0; reflexivity).
    destruct i as [|[|i]]; [injection E as <- <-; cbn; split; [lia|eauto]|discriminate E..].
Qed.

(** The [i]-th response belongs to the first request that has no final
    response among those before it (§9.2). *)
Theorem owner_spec ro e os x l n i j r : Answers ro e 0 os x l n -> nth_error l i = Some (j, r) ->
  j = finals 0 os (firstn i l) /\ exists q, nth_error os j = Some q.
Proof. intros H E. exact (answers_owner _ _ _ _ _ _ _ H os eq_refl i j r E). Qed.

(** The requests that wait are those after the answered ones. *)
Theorem answers_left ro e k os x l os' n : Answers ro e k os x l (os', n) -> exists done, os = done ++ os'.
Proof.
  intros H. remember (os', n) as s eqn:E. revert os' n E. induction H as [k os x|k q os x r x1 c l s R F _ IH|k q os x r x1 l s R F _ IH|k q os x r x1 c n R F C T];
    intros os' n0 E.
  - injection E as <- <-. exists []. reflexivity.
  - exact (IH _ _ E).
  - destruct (IH _ _ E) as (d & ->). exists (q :: d). reflexivity.
  - injection E as <- <-. exists [q]. reflexivity.
Qed.

(** ** Data that belongs to no request (§9.2, §6.3) *)
Theorem no_owner ro e k x l n : Answers ro e k [] x l n -> l = [] /\ n = ([], CNext x).
Proof. intros H. inversion H. auto. Qed.

(** What a client does with it: it SHOULD close, unless it is only CRLF,
    which can be dropped; it never becomes a response. *)
Inductive Unowned (lv : level) (x : bytes) : cnext -> Prop :=
| U_close : Unowned lv x CStop
| U_blank : blank x = true -> Unowned lv x (CNext [])
| U_adrift : ~ obeys lv Should -> Unowned lv x CAdrift.
Theorem unowned_should x n : blank x = false -> Unowned Should x n -> n = CStop.
Proof. intros B H. inversion H as [|B'|N]; subst; [reflexivity|congruence|destruct (N I)]. Qed.

(** ** One request: [Response.Exchange] *)
Definition none_yet : response := mkResponse (0, 0) 0 [] [] [] [].
Lemma then_other m x x2 r r2 x' c n : ClientThen m x (CRead r x' c) n -> ClientThen m x2 (CRead r2 x' c) n.
Proof. intros T. inversion T as [| | |? X| | |]; subst; try constructor. destruct X as [X|[X|X]]; discriminate X. Qed.

Theorem exchange_answers ro e k q x rs x' c : Response.Exchange rlenient (finished e) (offers_upgrade q) (req_method q) x rs x' c ->
  exists n, Answers ro e k [q] x (map (pair k) rs) ([], n) /\ ClientThen (req_method q) x (CRead (last rs none_yet) x' c) n.
Proof.
  induction 1 as [x r x' c R F|x r x1 c1 rs x' c R F _ (n & IH & T)].
  - assert (F' : is_final q r = true) by (unfold is_final; rewrite F; reflexivity).
    destruct c; [exists (CNext x')|exists CStop|exists (CSwitched x')]; (split; [|constructor]).
    + eapply A_final; [apply CS_read; exact R|exact F'|apply A_here].
    + eapply A_last; [apply CS_read; exact R|exact F'|discriminate|constructor].
    + eapply A_last; [apply CS_read; exact R|exact F'|discriminate|constructor].
  - exists n. split; [|exact (then_other _ _ _ _ _ _ _ _ T)].
    eapply A_interim; [apply CS_read; exact R|unfold is_final; rewrite F; reflexivity|exact IH].
Qed.

Theorem answers_exchange ro e k q x l n : Answers ro e k [q] x l ([], n) ->
  exists x' c, Response.Exchange rlenient (finished e) (offers_upgrade q) (req_method q) x (map snd l) x' c /\
    ClientThen (req_method q) x (CRead (last (map snd l) none_yet) x' c) n.
Proof.
  intros A. remember [q] as os eqn:O. remember ([], n) as s eqn:Z.
  assert (FI : forall r, is_final q r = false -> interim_up (offers_upgrade q) (rsp_status r) = true) by (intros r F; apply negb_false_iff in F; exact F).
  assert (FF : forall r, is_final q r = true -> interim_up (offers_upgrade q) (rsp_status r) = false) by (intros r F; apply negb_true_iff in F; exact F).
  induction A as [k os x|k q0 os x r x1 c0 l s R F _ IH|k q0 os x r x1 l s R F A' _|k q0 os x r x1 c n0 R F C T].
  - subst. discriminate Z.
  - injection O as -> ->. destruct (IH eq_refl Z) as (x' & c & E & T). exists x', c. inversion R as [? ? ? R'| | | | |]; subst.
    split; [exact (X_interim _ _ _ _ _ _ _ _ _ _ _ R' (FI _ F) E)|]. cbn [map snd]. destruct (map snd l) as [|r2 rs]; [inversion E|].
    exact (then_other _ _ _ _ _ _ _ _ T).
  - injection O as -> ->. destruct (no_owner _ _ _ _ _ _ A') as [-> ->]. injection Z as <-. exists x1, CKeep. inversion R as [? ? ? R'| | | | |]; subst.
    split; [exact (X_final _ _ _ _ _ _ _ _ R' (FF _ F))|constructor].
  - injection O as -> ->. injection Z as ->. exists x1, c. inversion R as [? ? ? R'| | | | |]; subst.
    split; [exact (X_final _ _ _ _ _ _ _ _ R' (FF _ F))|exact T].
Qed.

(** ** A client can always go on until something has to come first *)
Definition Halted (ro : rrole) (e : ending) (s : list request * cnext) : Prop :=
  match s with
  | (q :: _, CNext x) => exists v, ClientSays ro e (req_method q) x v /\ forall r x' c, v <> CRead r x' c
  | _ => True
  end.

Theorem answers_go_on ro e os k x : exists l s, Answers ro e k os x l s /\ Halted ro e s.
Proof.
  remember (length x) as n eqn:N. revert os k x N. induction n as [n IH] using lt_wf_ind. intros os k x ->.
  destruct os as [|q os]; [exists [], ([], CNext x); split; [apply A_here|exact I]|].
  pose proof (client_says_ok ro e (req_method q) x) as H. destruct (client_says ro e (req_method q) x) as [r x' c| | | |] eqn:V.
  2-5: exists [], (q :: os, CNext x); split; [apply A_here|]; eexists; split; [exact H|discriminate].
  assert (L : length x' < length x) by (inversion H as [? ? ? R| | | | |]; subst; exact (Resp_length _ _ _ _ _ _ _ R)).
  destruct (is_final q r) eqn:F.
  - destruct c.
    + destruct (IH _ L os (S k) x' eq_refl) as (l & s & A & D). exists ((k, r) :: l), s. split; [exact (A_final _ _ _ _ _ _ _ _ _ _ H F A)|exact D].
    + exists [(k, r)], (os, CStop). split; [eapply A_last; [exact H|exact F|discriminate|constructor]|destruct os; exact I].
    + exists [(k, r)], (os, CSwitched x'). split; [eapply A_last; [exact H|exact F|discriminate|constructor]|destruct os; exact I].
  - destruct (IH _ L (q :: os) k x' eq_refl) as (l & s & A & D). exists ((k, r) :: l), s. split; [exact (A_interim _ _ _ _ _ _ _ _ _ _ _ H F A)|exact D].
Qed.
