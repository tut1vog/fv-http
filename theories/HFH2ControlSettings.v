(** RFC 9113 §§6.5.2-6.5.3 and 6.9.2. A settings snapshot is for
    one direction. [None] means unlimited. [active] lists all maintained
    stream send windows in stable order, not the connection window. *)
From Stdlib Require Import List ZArith Bool Lia.
From FvHttp Require Import Bytes Spec HFH2Control.
Import ListNotations.
Local Open Scope Z_scope.

Record values := Values {
  capacity : Z;
  push : Z;
  concurrent : option Z;
  initial_window : Z;
  max_frame : Z;
  max_fields : option Z
}.

Definition defaults := Values 4096 1 None 65535 16384 None.
Definition max_window := 2147483647.
Definition max_payload := 16777215.
Record settings := State { peer : values; active : list Z }.
Definition initial := State defaults [].

Definition shift from to (ws : list Z) := map (fun w => w + (to - from)) ws.
Definition overflow ws := existsb (fun w => max_window <? w) ws.

Inductive answer := Applied (new : settings) | ConnectionFailure (reason : error).

(** Wire decoder ensures 16/32-bit input ranges. Unknown identifiers
    cover only settings not supported by any negotiated extension. *)
Definition set_one (sender : endpoint) (s : settings) (p : parameter) :=
  let '(key,v) := p in
  let '(Values h e m w f l) := peer s in
  let ws := active s in
  match key with
  | 1 => Applied (State (Values v e m w f l) ws)
  | 2 => if (v =? 0) || ((v =? 1) && match sender with Client => true | Server => false end)
         then Applied (State (Values h v m w f l) ws)
         else ConnectionFailure Protocol
  | 3 => Applied (State (Values h e (Some v) w f l) ws)
  | 4 => let ws' := shift w v ws in
         if (max_window <? v) || overflow ws'
         then ConnectionFailure FlowControl
         else Applied (State (Values h e m v f l) ws')
  | 5 => if (16384 <=? v) && (v <=? max_payload)
         then Applied (State (Values h e m w v l) ws)
         else ConnectionFailure Protocol
  | 6 => Applied (State (Values h e m w f (Some v)) ws)
  | _ => Applied s
  end.

Fixpoint apply_all who s ps :=
  match ps with
  | [] => Applied s
  | p :: tail =>
    match set_one who s p with
    | Applied next => apply_all who next tail
    | ConnectionFailure r => ConnectionFailure r end
  end.

Theorem ordered who s xs ys :
  apply_all who s (xs ++ ys) =
  match apply_all who s xs with
  | Applied t => apply_all who t ys
  | ConnectionFailure r => ConnectionFailure r end.
Proof.
  revert s. induction xs as [|x xs IH]; intros s; [reflexivity|].
  cbn [app apply_all]. destruct (set_one who s x); auto.
Qed.

Theorem unknown who s k v : ~ In k [1;2;3;4;5;6] ->
  set_one who s (k,v) = Applied s.
Proof.
  destruct s as [[h e m w f l] a]. cbn [set_one peer active].
  destruct k as [|p|p]; try reflexivity.
  destruct p as [[p|p|]|[p|p|]|]; try solve [intros N; exfalso; apply N; cbn; auto 7].
  all: destruct p; try reflexivity; intros N; exfalso; apply N; cbn; auto 7.
Qed.

Theorem skip_unsupported who s xs ys k v :
  ~ In k [1;2;3;4;5;6] ->
  apply_all who s (xs ++ (k,v)::ys) = apply_all who s (xs ++ ys).
Proof.
  intros N. rewrite !ordered. destruct (apply_all who s xs) as [t|]; [|reflexivity].
  cbn [apply_all]. rewrite (unknown who t k v N). reflexivity.
Qed.

Theorem last_table who s xs a b :
  apply_all who s (xs ++ [(1,a);(1,b)]) = apply_all who s (xs ++ [(1,b)]).
Proof.
  rewrite !ordered. destruct (apply_all who s xs) as [[[h e m w f l] ws]|]; reflexivity.
Qed.

Theorem server_omits s : apply_all Server s [] = Applied s.
Proof. reflexivity. Qed.

Theorem server_push_zero s v : v <> 0 ->
  set_one Server s (2,v) = ConnectionFailure Protocol.
Proof.
  intros H. apply Z.eqb_neq in H. destruct s as [[h e m w f l] a].
  cbn [set_one peer]. rewrite H, andb_false_r. reflexivity.
Qed.

Theorem bad_enable sender s v : v <> 0 -> v <> 1 ->
  set_one sender s (2,v) = ConnectionFailure Protocol.
Proof.
  intros A B. apply Z.eqb_neq in A,B. destruct s as [[h e m w f l] a].
  cbn [set_one peer]. rewrite A,B. reflexivity.
Qed.

Theorem frame_limits sender s t v :
  set_one sender s (5,v) = Applied t ->
  16384 <= v <= max_payload /\ max_frame (peer t) = v.
Proof.
  destruct s as [[h e m w f l] a]. cbn [set_one peer].
  destruct (_ && _) eqn:E; [|discriminate]. apply andb_true_iff in E as [L U].
  apply Z.leb_le in L,U. intros H. injection H as <-. auto.
Qed.

Theorem bad_frame sender s v :
  (v < 16384 \/ max_payload < v) ->
  set_one sender s (5,v) = ConnectionFailure Protocol.
Proof.
  destruct s as [[h e m w f l] a]. cbn [set_one peer].
  destruct (_ && _) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [L U]. apply Z.leb_le in L,U. lia.
Qed.

Theorem window_limit sender s v :
  max_window < v -> set_one sender s (4,v) = ConnectionFailure FlowControl.
Proof.
  destruct s as [[h e m w f l] a]. cbn [set_one peer].
  intros E. apply Z.ltb_lt in E. rewrite E. reflexivity.
Qed.

Theorem window_overflow sender s v w :
  In w (active s) -> max_window < w + (v - initial_window (peer s)) ->
  set_one sender s (4,v) = ConnectionFailure FlowControl.
Proof.
  destruct s as [[h e m old f l] a]. cbn [set_one peer active initial_window].
  intros I E. assert (A : overflow (shift old v a) = true).
  { unfold overflow. apply existsb_exists. exists (w + (v - old)).
    split; [apply in_map_iff; exists w; auto|apply Z.ltb_lt; exact E]. }
  rewrite A, orb_true_r. reflexivity.
Qed.

Theorem signed_delta sender s t v :
  set_one sender s (4,v) = Applied t ->
  active t = shift (initial_window (peer s)) v (active s) /\
  initial_window (peer t) = v /\ Forall (fun w => w <= max_window) (active t).
Proof.
  destruct s as [[h e m old f l] a]. cbn [set_one peer active initial_window].
  destruct (_ || _) eqn:E; [discriminate|]. intros H. injection H as <-.
  split; [reflexivity|]. split; [reflexivity|]. apply Forall_forall.
  intros w I. apply orb_false_iff in E as [_ F].
  destruct (Z_le_gt_dec w max_window); [assumption|].
  assert (G : overflow (shift old v a) = true).
  { unfold overflow. apply existsb_exists. exists w. split; [exact I|apply Z.ltb_lt; lia]. }
  congruence.
Qed.

Example signed_debt :
  apply_all Client (State defaults [20;65535]) [(4,10)] =
  Applied (State (Values 4096 1 None 10 16384 None) [-65505;10]).
Proof. reflexivity. Qed.

Example intermediate_error :
  apply_all Client (State defaults [max_window]) [(4,65536);(4,65535)] =
  ConnectionFailure FlowControl.
Proof. reflexivity. Qed.

(** A zero-length final DATA frame is the §6.9.1 exception. *)
Definition allowed_data (conn stream charge : Z) (fin : bool) :=
  (charge = 0 /\ fin = true) \/ (0 <= charge /\ charge <= conn /\ charge <= stream).

Theorem debt_blocks conn stream charge fin :
  stream < 0 -> allowed_data conn stream charge fin -> charge = 0 /\ fin = true.
Proof. unfold allowed_data. intros D [E|H]; [exact E|lia]. Qed.

Definition may_start values (current : nat) :=
  match concurrent values with None => True | Some n => Z.of_nat current < n end.

Theorem zero_exhausted v n :
  concurrent v = Some 0 -> ~ may_start v n.
Proof. unfold may_start. intros H. rewrite H. lia. Qed.

Definition short_zero sender v (short_lived justified : Prop) :=
  sender = Server -> concurrent v = Some 0 -> short_lived \/ justified.

Definition push_allowed (sender : endpoint) v :=
  sender = Server /\ push v = 1.

Theorem disabled_push who s t :
  set_one who s (2,0) = Applied t -> ~ push_allowed Server (peer t).
Proof.
  destruct s as [[h e m w f l] a]. cbn [set_one peer].
  intros H. injection H as <-. intros [_ D]. discriminate.
Qed.

Definition field_size (f : field) :=
  Z.of_nat (length (fst f)) + Z.of_nat (length (snd f)) + 32.
Definition section_size (fs : list field) := fold_right (fun f n => field_size f + n) 0 fs.

Inductive attempt := SendAnyway | Respect.
Definition advisory v fs choice :=
  choice = SendAnyway \/
  match max_fields v with None => True | Some n => section_size fs <= n end.

Definition enforce (limit : Z) fs := section_size fs <= limit.

Theorem may_exceed v fs : advisory v fs SendAnyway.
Proof. left. reflexivity. Qed.

Example stricter_local :
  let v := Values 4096 1 None 65535 16384 (Some 64) in
  advisory v [([x61],[])] Respect /\ ~ enforce 32 [([x61],[])].
Proof. split; [right; change (33 <= 64)|change (~ 33 <= 32)]; lia. Qed.
