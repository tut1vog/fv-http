(** The HTTP/1.1 client as a whole: which octets to write, when to wait
    for more, when the content may follow a held-back header section, when
    the next request may start, and when an exchange is incomplete.  The
    program outside only moves octets and keeps the clock. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require RefStream.
From FvHttp Require Import HFPipe HFClientConn HFAssoc HFClientRead HFH1Lifetime RefClient RefOutbound RefTransport RefEndpoint.
Import ListNotations.

(** [u_hold = Some n]: the content is held back and [n] octets of the
    header section are still to be written. *)
Record user := mkUser {
  u_conn : cconn; u_todo : list bytes; u_serial : bool; u_hold : option nat; u_fault : bool }.
Definition with_conn u k := mkUser k (u_todo u) (u_serial u) (u_hold u) (u_fault u).

Inductive command :=
| Write (w : bytes) | Listen (timed : bool)
| Report (i : nat) (r : response) (complete : bool)
| Finished (switched : bool) | Broken.
Inductive outcome := Wrote (n : nat) | Came (y : bytes) | Gone (e : ending) | TimedOut.

Definition writable u :=
  match c_mode (u_conn u) with
  | MSend | MQuiet =>
      match u_hold u with Some n => firstn n (c_left (u_conn u)) | None => c_left (u_conn u) end
  | _ => [] end.
Definition over u (c : command) := (c, with_conn u (paced_client (u_conn u) Abort)).
Definition user_receive u :=
  let k := u_conn u in
  if u_fault u then over u Broken else
  match c_wait k with
  | [] => match c_mode k with MSwitched => (Finished true, u) | _ => over u (Finished false) end
  | _ =>
    let '(t,fresh) := guarded_poll k in
    match fresh with
    | Some (i,r) => (Report i r (negb (unsafe_reuse r)),
        mkUser t (u_todo u) (u_serial u) (if rsp_status r =? 100 then None else u_hold u) (unsafe_reuse r))
    | None => match c_mode t with
        | MSend | MQuiet => (Listen (match u_hold u with Some _ => true | None => false end), with_conn u t)
        | _ => over (with_conn u t) Broken end
    end
  end.
Definition user_next u :=
  let k := u_conn u in
  match writable u with
  | _ :: _ => (Write (writable u), u)
  | [] =>
    match u_todo u with
    | x :: rest =>
      if is_nil_list (c_wait k) || negb (u_serial u) then
        let t := paced_client k (RefClient.Start x) in
        let v := mkUser t rest (u_serial u) (u_hold u) (u_fault u) in
        match writable v with
        | _ :: _ => if u_fault u then over u Broken else (Write (writable v), v)
        | [] => over u Broken end
      else user_receive u
    | [] => user_receive u
    end
  end.
Definition user_did u o :=
  match o with
  | Wrote n => let m := Nat.min n (length (writable u)) in
      mkUser (paced_client (u_conn u) (Sent m)) (u_todo u) (u_serial u)
        (option_map (fun h => h - m) (u_hold u)) (u_fault u)
  | Came y => with_conn u (paced_client (u_conn u) (Input y))
  | Gone e => with_conn u (paced_client (u_conn u) (Ended e))
  | TimedOut => mkUser (u_conn u) (u_todo u) (u_serial u) None (u_fault u)
  end.
(** Only a single request can hold its content back here. *)
Definition user_open xs serial hold :=
  match hold, xs with
  | Some _, [_] | None, _ => Some (mkUser cfresh xs serial hold false)
  | _, _ => None end.

(** ** Every run is one of the connection machine, at the permitted pace *)
Inductive UStep u : user -> Prop :=
| U_next : UStep u (snd (user_next u))
| U_did o : UStep u (user_did u o).
Inductive URun u : user -> Prop :=
| UR_here : URun u u
| UR_step v t : URun u v -> UStep v t -> URun u t.

Local Abbreviation paced := (PRun ua (fun _ => None) false false).
Lemma pace_one k ev : paced k (paced_client k ev).
Proof.
  assert (D : paced_client k ev = k \/
    (paced_client k ev = RefClient.client k ev /\ (may_start k = true \/ forall x, ev <> RefClient.Start x))).
  { destruct ev; cbn [paced_client]; try (right; split; [reflexivity|right; discriminate]).
    destruct (may_start k); auto. }
  destruct D as [->|[-> G]]; [constructor|].
  destruct (client_step k ev) as [->|S]; [constructor|].
  eapply PR_step; [constructor|]. split; [exact S|]. intros L.
  destruct G as [G|G]; [|rewrite (no_start k ev G) in L; lia].
  apply idempotent_pace. exact (proj1 (forallb_forall _ _) G).
Qed.
Lemma pace_trans c g a b k s t : PRun c g a b k s -> PRun c g a b s t -> PRun c g a b k t.
Proof. intros H. induction 1; [exact H|eapply PR_step; eassumption]. Qed.
Lemma pace_poll k : paced k (fst (guarded_poll k)).
Proof.
  unfold guarded_poll. destruct (nth_error _ _) as [[i r]|]; [|apply pace_one].
  destruct (unsafe_reuse r); [|apply pace_one]. eapply pace_trans; apply pace_one.
Qed.
Lemma receive_paced u : paced (u_conn u) (u_conn (snd (user_receive u))).
Proof.
  unfold user_receive. destruct (u_fault u); [apply pace_one|].
  destruct (c_wait (u_conn u)) as [|w ws]; [destruct (c_mode (u_conn u)); try constructor; apply pace_one|].
  pose proof (pace_poll (u_conn u)) as P. destruct (guarded_poll (u_conn u)) as [t [[i r]|]]; [exact P|].
  destruct (c_mode t); try exact P; (eapply pace_trans; [exact P|apply pace_one]).
Qed.
Lemma step_paced u v : UStep u v -> paced (u_conn u) (u_conn v).
Proof.
  intros [|[]]; try (apply pace_one); [|constructor].
  unfold user_next. destruct (writable u); [|constructor].
  destruct (u_todo u) as [|x xs]; [apply receive_paced|]. destruct (_ || _); [|apply receive_paced].
  cbv zeta. destruct (writable _); [apply pace_one|]. destruct (u_fault u); apply pace_one.
Qed.
Theorem user_paced u v : URun u v -> paced (u_conn u) (u_conn v).
Proof. induction 1; [constructor|]. eapply pace_trans; [eassumption|now apply step_paced]. Qed.

(** The whole command line request: [count] copies of one request.  A
    method that is not idempotent waits for each answer (RFC 9112 §9.3.2);
    a request that expects 100 or switches is sent once. *)
Definition user_session m t h b chunk expect up count serial :=
  match build_safe m t h b chunk expect up with
  | Some (w,n) =>
      if (1 <=? count) && ((count =? 1) || negb (expect || up || bytes_eqb m s_CONNECT)) then
        user_open (repeat w count) (serial || negb (can_pipeline m)) (if expect then Some n else None)
      else None
  | None => None end.
(** What has come of a response that is still being read. *)
Definition arriving u :=
  match c_wait (u_conn u) with q :: _ => RefStream.partial_r (req_method q) (c_in (u_conn u)) | [] => None end.
