From Stdlib Require Import List Bool Arith.
From FvHttp Require Export RefCore.
Import ListNotations.

Definition ua := mkCcfg RoleUA true Should.
Inductive client_event :=
| Start (u : bytes) | Sent (n : nat) | Input (y : bytes)
| Ended (e : ending) | Poll | Abort.
Definition shut k := mkCconn (c_all k) (c_in k) (c_end k) (c_sent k)
  (c_wait k) (c_got k) (c_out k) (c_left k) MClosed.

Definition answer k q os r z c :=
  let final := is_final q r in
  let mode := if final then
    match c with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end
    else if says_close (rsp_fields r) then MClosed else c_mode k in
  mkCconn (c_all k) z (c_end k) (c_sent k) (if final then os else c_wait k)
    (c_got k ++ [(c_owner k,r)]) (c_out k) (c_left k) mode.

Definition poll k :=
  match c_wait k with
  | [] => k
  | q :: os =>
    match client_says RoleUA (c_end k) (req_method q) (c_in k) with
    | CRead r z c => answer k q os r z c
    | CWait => k
    | _ => shut k
    end
  end.
Definition ready k :=
  match c_mode k, c_left k, c_end k with
  | MSend, [], EOpen =>
    match c_wait k, c_in k with [], _ :: _ => false | _, _ => true end
  | _, _, _ => false
  end.
Definition enqueue k u q :=
  mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q])
    (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend).
Definition client k ev :=
  match c_mode k with
  | MClosed => k
  | MSwitched => match ev with Abort => shut k | _ => k end
  | _ =>
    match ev with
    | Start u => if ready k then
        match check_q u with Some q => enqueue k u q | None => k end else k
    | Sent n => mkCconn (c_all k) (c_in k) (c_end k) (c_sent k) (c_wait k)
        (c_got k) (c_out k ++ firstn n (c_left k)) (skipn n (c_left k)) (c_mode k)
    | Input y => match c_end k with
        | EOpen => mkCconn (c_all k ++ y) (c_in k ++ y) EOpen (c_sent k) (c_wait k)
            (c_got k) (c_out k) (c_left k) (c_mode k)
        | _ => k end
    | Ended e => match c_end k, e with
        | EOpen, (EFin | ELost) => mkCconn (c_all k) (c_in k) e (c_sent k) (c_wait k)
            (c_got k) (c_out k) (c_left k) (c_mode k)
        | _, _ => k end
    | Poll => poll k
    | Abort => shut k
    end
  end.

Lemma poll_ok k : reads k -> poll k = k \/ KStep ua k (poll k).
Proof.
  intros R. unfold poll. destruct (c_wait k) as [|q os] eqn:W; [auto|].
  pose proof (client_says_ok RoleUA (c_end k) (req_method q) (c_in k)) as H.
  destruct (client_says _ _ _ _) as [r z c| | | |]; try (right; apply K_close); try (left; reflexivity).
  right. unfold answer. destruct (is_final q r) eqn:F.
  - eapply K_final; eassumption.
  - eapply K_interim; eassumption.
Qed.
Lemma ready_ok k : ready k = true ->
  c_mode k = MSend /\ c_left k = [] /\ c_end k = EOpen /\ (c_wait k = [] -> c_in k = []).
Proof.
  unfold ready. destruct (c_mode k), (c_left k), (c_end k); try discriminate.
  destruct (c_wait k), (c_in k); intuition discriminate.
Qed.
Lemma client_step k ev : client k ev = k \/ KStep ua k (client k ev).
Proof.
  unfold client. destruct (c_mode k) eqn:M; try (left; reflexivity);
    try (destruct ev; [left; reflexivity..|right; apply K_close]); rewrite <- M;
    assert (R : reads k) by (unfold reads; auto);
    destruct ev.
  all: try (apply poll_ok; assumption).
  all: try (right; apply K_close).
  all: try (right; apply K_write; [exact R|symmetry; apply firstn_skipn]).
  all: try (destruct (c_end k) eqn:E, e; try (left; reflexivity); right; apply K_end; congruence).
  all: try (destruct (c_end k) eqn:E; [right; apply K_arrive; congruence|auto|auto]).
  all: try (destruct (ready k) eqn:B; try (left; reflexivity)).
  all: destruct (check_q u) eqn:C; try (left; reflexivity).
  all:
    destruct (ready_ok _ B) as (A & L & O & I);
    destruct (checked_q _ _ C) as (cl & U);
    right; apply (K_start _ _ _ _ cl); try assumption; intros D; discriminate.
Qed.

Theorem client_sound events : KRun ua cfresh (fold_left client events cfresh).
Proof.
  enough (forall k, KRun ua cfresh k -> KRun ua cfresh (fold_left client events k))
    by (apply H; constructor).
  induction events as [|ev es IH]; simpl; intros k K; [exact K|].
  apply IH. destruct (client_step k ev) as [->|S]; [exact K|eapply KR_step; eauto].
Qed.
Corollary ownership events i r :
  let k := fold_left client events cfresh in
  In (i,r) (c_got k) -> Owns RoleUA (c_sent k) i r.
Proof. apply (client_owner _ _ _ _ (client_sound events)). Qed.

Theorem start_progress k u q c : ready k = true -> ReqOctets strict u q c ->
  exists q', client k (Start u) = enqueue k u q' /\ req_sim q q'.
Proof.
  intros B U. destruct (check_q_productive _ _ _ U) as (a & A & R).
  unfold client. rewrite (proj1 (ready_ok _ B)), B, A. eauto.
Qed.
Theorem poll_progress k q os r z c : reads k -> c_wait k = q :: os ->
  Resp rlenient (finished (c_end k)) (req_method q) (c_in k) r z c ->
  exists r' c', client k Poll = answer k q os r' z c' /\ rsp_sim r r'.
Proof.
  intros M W H. destruct (spec_resp_complete _ _ _ _ _ _ _ H) as (a & b & A & R).
  unfold client. destruct M as [->| ->]; unfold poll; rewrite W; unfold client_says; rewrite A; eauto.
Qed.

(** The application supplies a method, origin and target, not raw header
    fragments. The tail retained for Expect is the actual encoded payload. *)
From Stdlib Require Import Strings.String.
Definition build m t h b (chunk expect up : bool) :=
  let tr := if chunk then [(list_byte_of_string "x-ref", list_byte_of_string "done")] else [] in
  let fs := (if expect then [(s_expect,s_100_continue)] else []) ++
            (if up then [(s_connection,s_upgrade);(s_upgrade,list_byte_of_string "ref")] else []) ++
            (if chunk then [(list_byte_of_string "trailer",list_byte_of_string "x-ref")] else []) in
  let u := make_request m t h fs chunk b tr in
  match check_q u with
  | Some q => if bytes_eqb (req_method q) m && bytes_eqb (req_target q) t &&
                 bytes_list_eqb (field_values s_host (req_fields q)) [h] &&
                 bytes_eqb (req_body q) b
              then Some (u, List.length u - List.length (payload chunk b tr)) else None
  | None => None end.
