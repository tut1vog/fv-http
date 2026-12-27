(** The closed system of [RefClosed] in motion: one schedule, as a program,
    in which the three take turns and what has been written arrives whole.
    Two requests of one user go through the proxy, each on a connection of
    its own to a server; both are answered, and everybody closes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H1Ser HFDuplex HFSeq HFClientConn HFServerConn RefLife HFConn RefPolicy RefDesk RefRelay RefRelayJoint RefClosed.
From FvHttp Require HFUri RefUser Response HFClientRead HFServerRead.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Abbreviation B := HFUri.B.

(** What [b] has beyond [a]. *)
Definition more a b := if bytes_eqb (firstn (length a) b) a then skipn (length a) b else [].
Lemma more_begins a b : more a b <> [] -> Begins (a ++ more a b) b.
Proof.
  unfold more. destruct (bytes_eqb _ _) eqn:E; [|congruence]. intros _. apply bytes_eqb_eq in E. exists []. rewrite app_nil_r.
  symmetry. transitivity (firstn (length a) b ++ skipn (length a) b); [now rewrite E|apply firstn_skipn].
Qed.
Definition user_turn y := let '(Sys u g t r ds) := y in if g then y else
  match RefUser.user_next u with
  | (RefUser.Write w,v) => Sys (RefUser.user_did v (RefUser.Wrote (length w))) false t r ds
  | (RefUser.Listen _,v) => match more (c_all (RefUser.u_conn u)) (d_sent (ledger t)) with [] => y | n => Sys (RefUser.user_did v (RefUser.Came n)) false t r ds end
  | (RefUser.Report _ _ _,v) => Sys v false t r ds
  | (_,v) => Sys v true t r ds end.
Definition relay_turn y := let '(Sys u g t r ds) := y in let W := ledger t in
  let go o ev := Sys u g (t ++ [ev]) (relay_did r o) (joins ev ds) in
  match fst (relay_next r) with
  | Dial => go Connected Opened
  | WriteDown w => go (SentDown (length w)) (Put (firstn (length w) w))
  | WriteUp w => go (SentUp (length w)) (UpPut (firstn (length w) w))
  | ReadDown => match more (d_came W) (c_out (RefUser.u_conn u)) with
      | [] => if g && bytes_eqb (d_came W) (c_out (RefUser.u_conn u)) then go (DownEnds EFin) (Ended EFin) else y
      | n => go (FromDown n) (Came n) end
  | ReadUp => match rev (d_ups W), rev ds with
      | (_,v) :: _, (h,_) :: _ => match more (u_came v) (out_of h) with [] => y | n => go (FromUp n) (UpCame n) end
      | _,_ => y end
  | Proceed | Release => Sys u g t (snd (relay_next r)) ds
  | Quit => y end.
Definition through r := match r_phase r with Asking _ _ _ _ | Hearing _ _ _ _ _ => false | _ => true end.
Definition desk_turn y := let '(Sys u g t r ds) := y in
  match rev ds with
  | [] => y
  | (h,k) :: m => let go p := Sys u g t r (rev m ++ [p]) in
      match desk_next k with
      | DProceed => go (h,desk_decide None k)
      | DWrite w => go (h ++ [EvOut (firstn (length w) w)],desk_did k (DWrote (length w)))
      | DRead => match nth_error (d_ups (ledger t)) (length (rev m)) with
          | Some (_,v) => match more (in_of h) (u_sent v) with
              | [] => if through r && bytes_eqb (in_of h) (u_sent v) then go (h ++ [EvEnd EFin],desk_did k (DGone EFin)) else y
              | n => go (h ++ [EvIn n],desk_did k (DCame n)) end
          | None => y end
      | DStop => y end end.

Lemma user_turns u0 y : Closed u0 y -> Closed u0 (user_turn y).
Proof.
  intros C. destruct y as [u g t r ds]. unfold user_turn. destruct g; [exact C|]. destruct (RefUser.user_next u) as [c v] eqn:N.
  destruct c as [w|b|i p b|b|]; try (eapply CL_move; [exact C|econstructor; eauto; fail]).
  destruct (more _ _) eqn:E; [exact C|]. rewrite <- E. eapply CL_move; [exact C|]. eapply MV_user_reads; [exact N|]. apply more_begins. congruence.
Qed.
Lemma relay_turns u0 y : Closed u0 y -> Closed u0 (relay_turn y).
Proof.
  intros C. destruct y as [u g t r ds]. unfold relay_turn. destruct (fst (relay_next r)) eqn:N; try exact C;
    try (eapply CL_move; [exact C|]; first [apply MV_relay; rewrite N; auto; fail|apply MV_relay_does; [rewrite N; constructor; auto|exact I]]).
  - destruct (more _ _) eqn:E.
    + destruct (g && _) eqn:G; [|exact C]. apply andb_true_iff in G as [-> G]. apply bytes_eqb_eq in G. eapply CL_move; [exact C|]. apply MV_relay_does; [rewrite N; constructor; discriminate|]. split; [reflexivity|exact G].
    + rewrite <- E. eapply CL_move; [exact C|]. apply MV_relay_does; [rewrite N; constructor|]. apply more_begins. congruence.
  - destruct (rev (d_ups _)) as [|[i v] ups] eqn:Eu; [exact C|]. destruct (rev ds) as [|[h k] m] eqn:Ed; [exact C|]. destruct (more _ _) eqn:E; [exact C|]. rewrite <- E.
    eapply CL_move; [exact C|]. apply MV_relay_does; [rewrite N; constructor|]. exists v,h,k. split; [|apply more_begins; congruence].
    exists (rev ups),i,(rev m). apply (f_equal (@rev _)) in Eu, Ed. rewrite rev_involutive in Eu, Ed. auto.
Qed.
Lemma desk_turns u0 y : Closed u0 y -> Closed u0 (desk_turn y).
Proof.
  intros C. destruct y as [u g t r ds]. unfold desk_turn. destruct (rev ds) as [|[h k] m] eqn:Ed; [exact C|].
  apply (f_equal (@rev _)) in Ed. rewrite rev_involutive in Ed. cbn [rev] in Ed. destruct (desk_next k) eqn:N; [| | |exact C].
  - eapply CL_move; [exact C|]. rewrite Ed. now apply MV_desk_writes.
  - destruct (nth_error _ _) as [[i v]|] eqn:Nv; [|exact C]. destruct (more _ _) eqn:E.
    + destruct (through r && _) eqn:G; [|exact C]. apply andb_true_iff in G as [Th G]. apply bytes_eqb_eq in G. eapply CL_move; [exact C|]. rewrite Ed. eapply MV_desk_ends; [exact N|exact Nv|discriminate|].
      intros _. split; [|exact G]. apply nth_lt in Nv. unfold released, through in *. destruct (r_phase r); try discriminate; exact Nv.
    + rewrite <- E. eapply CL_move; [exact C|]. rewrite Ed. eapply MV_desk_reads; [exact N|exact Nv|]. apply more_begins. congruence.
  - eapply CL_move; [exact C|]. rewrite Ed. now apply MV_desk_decides.
Qed.
Fixpoint rounds n y := match n with 0 => y | S n => rounds n (desk_turn (relay_turn (user_turn y))) end.
Theorem rounds_closed u0 n y : Closed u0 y -> Closed u0 (rounds n y).
Proof. revert y. induction n as [|n IH]; intros y C; [exact C|]. apply IH, desk_turns, relay_turns, user_turns, C. Qed.

Definition two_gets := match RefUser.user_session (B "GET") (B "/") (B "a") [] false false false 2 true with Some u => u | None => RefUser.mkUser cfresh [] true None true end.
Definition played := rounds 60 (system_open two_gets).
Definition outcome y := (map (fun p => (fst p,rsp_status (snd p),rsp_body (snd p))) (c_got (RefUser.u_conn (y_user y))),y_gone y,fst (relay_next (y_relay y)),map (fun p => desk_next (snd p)) (y_desks y)).
Theorem two_gets_served : RefUser.u_conn two_gets = cfresh /\ Closed two_gets played /\
  outcome played = ([(0,200,B "REF");(1,200,B "REF")],true,Quit,[DStop;DStop]).
Proof. split; [vm_compute; reflexivity|]. split; [apply rounds_closed; constructor|vm_compute; reflexivity]. Qed.

(** ** A HEAD that breaks off on its way to the server (REF-R1)
    The server has read one octet when it loses the connection, and refuses
    what it has: the method was not there. Such an execution is reachable
    ([head_cut_short]), and then HF's machine frames the refusal for some
    method other than HEAD ([head_unread]). So [heads_known], the premise of
    [closed_answers], does not hold in every execution and cannot be
    proved. What it excludes does no harm here: the refusal has no content,
    the proxy passes it on, and the user has it as the answer to its
    request. Whether the conclusion always holds without the premise is
    open ([RefClosed.answers_without_premise]). *)
Inductive bid := Decide | Take (n : nat) | Lose | Give.
Definition desk_bid b y := let '(Sys u g t r ds) := y in
  match ds, nth_error (d_ups (ledger t)) 0 with
  | [(h,k)], Some (_,v) =>
      let go p := Sys u g t r [p] in
      match b, desk_next k with
      | Decide, DProceed => go (h,desk_decide None k)
      | Take n, DRead => let new := firstn n (skipn (length (in_of h)) (u_sent v)) in
          if bytes_eqb (firstn (length (in_of h)) (u_sent v)) (in_of h) then go (h ++ [EvIn new],desk_did k (DCame new)) else y
      | Lose, DRead => go (h ++ [EvEnd ELost],desk_did k (DGone ELost))
      | Give, DWrite w => go (h ++ [EvOut (firstn (length w) w)],desk_did k (DWrote (length w)))
      | _, _ => y end
  | _, _ => y end.
Lemma bid_closed u0 b y : Closed u0 y -> Closed u0 (desk_bid b y).
Proof.
  intros C. destruct y as [u g t r ds]. unfold desk_bid. destruct ds as [|[h k] [|p m]]; try exact C. destruct (nth_error _ 0) as [[i v]|] eqn:Nv; [|exact C].
  destruct b as [|n| |], (desk_next k) eqn:N; try exact C.
  - eapply CL_move; [exact C|]. exact (MV_desk_decides u g t r [] h k [] None N).
  - destruct (bytes_eqb _ _) eqn:E; [|exact C]. apply bytes_eqb_eq in E. eapply CL_move; [exact C|]. refine (MV_desk_reads u g t r [] h k [] _ i v N Nv _).
    exists (skipn n (skipn (length (in_of h)) (u_sent v))). rewrite <- app_assoc, firstn_skipn. rewrite <- E at 1. symmetry. apply firstn_skipn.
  - eapply CL_move; [exact C|]. apply (MV_desk_ends u g t r [] h k [] ELost i v N Nv); discriminate.
  - eapply CL_move; [exact C|]. exact (MV_desk_writes u g t r [] h k [] _ _ N (Nat.le_refl _)).
Qed.
Fixpoint without_desk n y := match n with O => y | S n => without_desk n (relay_turn (user_turn y)) end.
Lemma without_closed u0 n y : Closed u0 y -> Closed u0 (without_desk n y).
Proof. revert y. induction n as [|n IH]; intros y C; [exact C|]. apply IH, relay_turns, user_turns, C. Qed.
Definition one_head := match RefUser.user_session (B "HEAD") (B "/") (B "a") [] false false false 1 true with Some u => u | None => RefUser.mkUser cfresh [] true None true end.
Definition cut_head := rounds 30 (fold_left (fun y b => desk_bid b y) [Decide;Take 1;Decide;Lose;Decide;Give] (without_desk 12 (system_open one_head))).
Theorem head_cut_short : RefUser.u_conn one_head = cfresh /\ Closed one_head cut_head /\
  map (fun p => (in_of (fst p),desk_next (snd p))) (y_desks cut_head) = [(B "H",DStop)] /\
  map (fun p => match HFClientRead.client_says Response.RoleUA HFServerRead.EFin (B "GET") (out_of (fst p)) with HFClientRead.CRead r _ _ => (rsp_status r,length (rsp_body r)) | _ => (0,0) end) (y_desks cut_head) = [(400,0)] /\
  outcome cut_head = ([(0,400,[])],true,Quit,[DStop]).
Proof.
  split; [vm_compute; reflexivity|]. split.
  { apply rounds_closed. cbn [fold_left]. do 6 apply bid_closed. apply without_closed. constructor. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

(** Of a server that has "H" and refuses it. *)
Definition hi := mkRequest (B "HI") (B "/") (1,1) [(B "Host",B "a")] [] [].
Theorem head_unread s st m : SRun origin sfresh s -> s_all s = B "H" -> nth_error (s_log s) 0 = Some (Refused st m) -> m <> s_HEAD.
Proof.
  intros R A N. destruct (log_refused_at _ _ _ _ _ R N) as (e & x & z & y & M & K & E). cbn [firstn] in K. rewrite A in K. inversion K; subst.
  assert (V : ReqOctets strict (ser hi) hi false) by (split; [vm_compute; discriminate|]; intros w; exact (ser_roundtrip hi w ltac:(vm_compute; reflexivity))).
  destruct (refused_method (ser hi) hi false [] x (z ++ B "I / HTTP/1.1" ++ skipn 13 (ser hi)) m V) as [->|[X _]]; [|exact (proj1 (proj2 M))|discriminate|exact X].
  rewrite app_nil_r, app_assoc. replace (x ++ z) with (B "H"). vm_compute. reflexivity.
Qed.
