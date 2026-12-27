(** * IV595 to IV598: runs of nginx's response model, and what each rule is for

    Computed runs ([ndo]) of [NgxRespGen]:

    - [two_made]: with all four rules, two requests, one response for each,
      all octets with the kernel.  The bodies are parameters, so the two
      responses may be equal or not;
    - [one_left]: a request may stay without a response;
    - [made_twice] ([g_once] off): two responses for one object, more than
      requests accepted;
    - [none_made] ([g_full] off): the handler of the first request makes no
      response, the connection goes on, and the first octets on the wire
      are the response for the second request.  nginx has no state that
      would show it; so the handler's contract IV-O400 is needed;
    - [lost] ([g_drain] off): octets of a response are dropped, and what
      the kernel took no longer begins the texts;
    - [early] ([g_wait] off): a response is begun before its request is at
      its end.  This one is no fault: nginx does it, and it is outside the
      domain (IV-O402).

    Runs of a function model; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar H1Ser HapHeaders HapReqLine.
From IVLife Require Import HapRespObs NgxRespGen RespText NgxRespText NgxServed.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Computing steps *)
Inductive ncmd := GNew (sid : nat) | GHand | GBody | GHead (i : nat) (h b : bytes) | GPass (k : nat) | GSend (k : nat) | GKeep.
Definition on_if (c b : bool) : bool := negb c || b.
Definition ndo (u : grules) (greq : nat) (s : nst) (c : ncmd) : option nst :=
  if n_over s then None else
  match c, n_obj s with
  | GNew sid, None => if existsb (Nat.eqb sid) (n_own s) then None else Some (Nst (Some sid) false true false [] (n_out s) false (n_wire s) (n_own s ++ [sid]) (n_acc s) (n_gen s))
  | GHand, Some sid => if n_hand s then None else Some (Nst (Some sid) true (n_left s) (n_sent s) (n_rest s) (n_out s) false (n_wire s) (n_own s) (n_acc s) (n_gen s))
  | GBody, Some sid => if n_hand s && n_left s && (length (n_acc s) <? greq) then Some (Nst (Some sid) true false (n_sent s) (n_rest s) (n_out s) false (n_wire s) (n_own s) (n_acc s ++ [sid]) (n_gen s)) else None
  | GHead i h b, Some sid => if n_hand s && is_nil (n_rest s) && negb (is_nil h) && on_if (g_once u) (negb (n_sent s)) && on_if (g_wait u) (negb (n_left s)) && match nth_error (n_own s) i with Some x => x =? sid | None => false end
      then Some (Nst (Some sid) true (n_left s) true b (n_out s ++ h) false (n_wire s) (n_own s) (n_acc s) (n_gen s ++ [(sid, h ++ b)])) else None
  | GPass (S k), Some sid => match n_rest s with [] => None | x :: l => Some (Nst (Some sid) (n_hand s) (n_left s) (n_sent s) (skipn k l) (n_out s ++ x :: firstn k l) false (n_wire s) (n_own s) (n_acc s) (n_gen s)) end
  | GSend (S k), _ => match n_out s with [] => None | x :: l => Some (Nst (n_obj s) (n_hand s) (n_left s) (n_sent s) (n_rest s) (skipn k l) false (n_wire s ++ x :: firstn k l) (n_own s) (n_acc s) (n_gen s)) end
  | GKeep, Some sid => if n_hand s && negb (n_left s) && on_if (g_drain u) (is_nil (n_out s)) && on_if (g_full u) (n_sent s && is_nil (n_rest s)) then Some (Nst None false false false [] [] false (n_wire s) (n_own s) (n_acc s) (n_gen s)) else None
  | _, _ => None
  end.
Lemma nil_b (l : bytes) : is_nil l = true -> l = []. Proof. destruct l; [reflexivity|discriminate]. Qed.
Lemma on_if_ok c b : on_if c b = true -> c = true -> b = true. Proof. destruct c; [exact (fun H _ => H)|discriminate]. Qed.
Section DO.
Variables (u : grules) (greq : nat) (T : nat -> bytes -> Prop).
Definition Made (c : ncmd) : Prop := match c with GHead i h b => T i (h ++ b) | _ => True end.
Lemma ndo_step s c s' : ndo u greq s c = Some s' -> Made c -> nstep u greq T s s'.
Proof.
  unfold ndo. destruct (n_over s) eqn:Ov; [discriminate|]. destruct c as [sid| | |i h b|[|k]|[|k]|]; destruct (n_obj s) as [o|] eqn:Eo; try discriminate.
  - destruct (existsb _ _) eqn:E; [discriminate|]. intros H _. injection H as <-. apply NNew; [exact Ov|exact Eo|]. intros I. assert (X : existsb (Nat.eqb sid) (n_own s) = true) by (apply existsb_exists; exists sid; split; [exact I|apply Nat.eqb_refl]). congruence.
  - destruct (n_hand s) eqn:Eh; [discriminate|]. intros H _. injection H as <-. apply NHand; assumption.
  - destruct (_ && _) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as [[G1 G2] G3]. apply Nat.ltb_lt in G3. intros H _. injection H as <-. apply NBody; assumption.
  - destruct (_ && _) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as [[[[[G1 G2] G3] G4] G5] G6]. intros H M. injection H as <-. apply NHead with (i := i); try assumption.
    + exact (nil_b _ G2).
    + intros ->. discriminate G3.
    + intros U. apply negb_true_iff. exact (on_if_ok _ _ G4 U).
    + intros U. apply negb_true_iff. exact (on_if_ok _ _ G5 U).
    + destruct (nth_error (n_own s) i) as [x|]; [|discriminate G6]. apply Nat.eqb_eq in G6. congruence.
  - destruct (n_rest s) as [|x l] eqn:Er; [discriminate|]. intros H _. injection H as <-. apply NPass; try assumption; [|discriminate]. rewrite Er. cbn. rewrite firstn_skipn. reflexivity.
  - destruct (n_out s) as [|x l] eqn:Er; [discriminate|]. intros H _. injection H as <-. rewrite <- Eo. apply NSend; try assumption; [|discriminate]. rewrite Er. cbn. rewrite firstn_skipn. reflexivity.
  - destruct (n_out s) as [|x l] eqn:Er; [discriminate|]. intros H _. injection H as <-. rewrite <- Eo. apply NSend; try assumption; [|discriminate]. rewrite Er. cbn. rewrite firstn_skipn. reflexivity.
  - destruct (_ && _) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as [[[G1 G2] G3] G4]. apply negb_true_iff in G2. intros H _. injection H as <-. apply NKeep with (sid := o); try assumption.
    + intros U. exact (nil_b _ (on_if_ok _ _ G3 U)).
    + intros U. pose proof (on_if_ok _ _ G4 U) as X. apply andb_true_iff in X as [X1 X2]. split; [exact X1|exact (nil_b _ X2)].
Qed.
Fixpoint ngo (s : nst) (cs : list ncmd) : option nst := match cs with [] => Some s | c :: cs' => match ndo u greq s c with Some s' => ngo s' cs' | None => None end end.
Lemma ngo_run cs : forall s s', nrun u greq T s -> ngo s cs = Some s' -> Forall Made cs -> nrun u greq T s'.
Proof.
  induction cs as [|c cs IH]; intros s s' R H M; cbn [ngo] in H; [injection H as <-; exact R|]. destruct (ndo u greq s c) as [s1|] eqn:E; [|discriminate].
  exact (IH s1 s' (NRS _ _ _ _ _ R (ndo_step _ _ _ E (Forall_inv M))) H (Forall_inv_tail M)).
Qed.
End DO.

(** ** The responses *)
Definition m_post : bytes := s2b "POST".
Definition reply (body : bytes) : nresp := NResp 200 (s2b "OK") [(s2b "Server", s2b "nginx"); (s2b "Content-Type", s2b "text/plain")] [] true [(s2b "X-Request", s2b "a")] body.
Definition hi : bytes := s2b "hi".
Definition ho : bytes := s2b "ho".
Lemma reply_ok body : length body < 1000 -> nresp_ok (reply body).
Proof.
  intros L. split; cbn [reply nr_code nr_why nr_pre nr_mid nr_post nr_body].
  - split; [apply Nat.leb_le; reflexivity|apply Nat.ltb_lt; reflexivity].
  - split; discriminate.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - apply N.le_trans with 1000%N; [|unfold ullong_max; vm_compute; discriminate]. lia.
Qed.
Definition N1 : bytes := Eval vm_compute in ngx_text m_post (reply hi).
Definition N2 : bytes := Eval vm_compute in ngx_text m_post (reply ho).
(** A text cut in header and content. *)
Definition head_of (t : bytes) : bytes := firstn (length t - 2) t.
Definition body_of (t : bytes) : bytes := skipn (length t - 2) t.

Definition make (i : nat) (t : bytes) : list ncmd := [GHead i (head_of t) (body_of t); GSend 20; GPass 2; GSend 1000].
Definition serve (sid i : nat) (t : bytes) : list ncmd := [GNew sid; GHand; GBody] ++ make i t ++ [GKeep].
Section RUNS.
Variables (T : nat -> bytes -> Prop) (a b : bytes).
Hypotheses (Ha : a = N1 \/ a = N2) (Hb : b = N1 \/ b = N2) (Ta : T 0 a) (Tb : T 1 b).
Lemma made_of i t : T i t -> Forall (Made T) (make i t).
Proof. intros M. repeat constructor. cbn. unfold head_of, body_of. rewrite firstn_skipn. exact M. Qed.
Lemma served_of sid i t : T i t -> Forall (Made T) (serve sid i t).
Proof. intros M. unfold serve. apply Forall_app. split; [repeat constructor|]. apply Forall_app. split; [exact (made_of i t M)|repeat constructor]. Qed.
Theorem two_made : exists n, nrun ngx 2 T n /\ n_gen n = [(7, a); (5, b)] /\ n_own n = [7; 5] /\ n_acc n = [7; 5] /\ n_wire n = a ++ b /\ made n = [(0, a); (1, b)].
Proof.
  destruct (ngo ngx 2 ns0 (serve 7 0 a ++ serve 5 1 b)) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run ngx 2 T _ ns0 n (NR0 _ _ _) E); apply Forall_app; split; apply served_of; assumption|].
    clear Ta Tb. destruct Ha as [->| ->], Hb as [->| ->]; vm_compute in E; injection E as <-; repeat split; vm_compute; reflexivity.
  - exfalso. clear Ta Tb. destruct Ha as [->| ->], Hb as [->| ->]; vm_compute in E; discriminate E.
Qed.
Theorem one_left : exists n, nrun ngx 2 T n /\ n_acc n = [7; 5] /\ n_gen n = [(7, a)].
Proof.
  destruct (ngo ngx 2 ns0 (serve 7 0 a ++ [GNew 5; GHand; GBody])) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run ngx 2 T _ ns0 n (NR0 _ _ _) E); apply Forall_app; split; [apply served_of; assumption|repeat constructor]|].
    clear Ta Tb. destruct Ha as [->| ->]; vm_compute in E; injection E as <-; repeat split; vm_compute; reflexivity.
  - exfalso. clear Ta Tb. destruct Ha as [->| ->]; vm_compute in E; discriminate E.
Qed.
Theorem made_twice : exists n, nrun (GRules false true true true) 2 T n /\ n_acc n = [7] /\ n_gen n = [(7, a); (7, a)] /\ ngo ngx 2 ns0 ([GNew 7; GHand; GBody] ++ make 0 a ++ make 0 a) = None.
Proof.
  destruct (ngo (GRules false true true true) 2 ns0 ([GNew 7; GHand; GBody] ++ make 0 a ++ make 0 a)) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run _ 2 T _ ns0 n (NR0 _ _ _) E); repeat (apply Forall_app; split); try (apply made_of; assumption); repeat constructor|].
    clear Ta Tb. destruct Ha as [->| ->]; vm_compute in E; injection E as <-; repeat split; vm_compute; reflexivity.
  - exfalso. clear Ta Tb. destruct Ha as [->| ->]; vm_compute in E; discriminate E.
Qed.
Theorem none_made : exists n, nrun (GRules true true false true) 2 T n /\ n_acc n = [7; 5] /\ n_gen n = [(5, b)] /\ n_wire n = b /\ made n = [(1, b)] /\ map fst (n_gen n) <> firstn (length (n_gen n)) (n_acc n).
Proof.
  destruct (ngo (GRules true true false true) 2 ns0 ([GNew 7; GHand; GBody; GKeep] ++ serve 5 1 b)) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run _ 2 T _ ns0 n (NR0 _ _ _) E); apply Forall_app; split; [repeat constructor|apply served_of; assumption]|].
    clear Ta Tb. destruct Hb as [->| ->]; vm_compute in E; injection E as <-; (repeat split; try (vm_compute; reflexivity)); vm_compute; discriminate.
  - exfalso. clear Ta Tb. destruct Hb as [->| ->]; vm_compute in E; discriminate E.
Qed.
Theorem lost : exists n, nrun (GRules true false true true) 2 T n /\ n_gen n = [(7, a); (5, b)] /\ n_out n = [] /\ n_rest n = [] /\ n_wire n = head_of a ++ b /\ n_wire n <> a ++ b.
Proof.
  destruct (ngo (GRules true false true true) 2 ns0 ([GNew 7; GHand; GBody; GHead 0 (head_of a) (body_of a); GSend 1000; GPass 2; GKeep] ++ serve 5 1 b)) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run _ 2 T _ ns0 n (NR0 _ _ _) E); apply Forall_app; split; [repeat constructor; cbn; unfold head_of, body_of; rewrite firstn_skipn; exact Ta|apply served_of; assumption]|].
    clear Ta Tb. destruct Ha as [->| ->], Hb as [->| ->]; vm_compute in E; injection E as <-; (repeat split; try (vm_compute; reflexivity)); vm_compute; discriminate.
  - exfalso. clear Ta Tb. destruct Ha as [->| ->], Hb as [->| ->]; vm_compute in E; discriminate E.
Qed.
Theorem early : exists n, nrun (GRules true true true false) 2 T n /\ n_acc n = [] /\ n_gen n = [(7, a)] /\ ngo ngx 2 ns0 ([GNew 7; GHand] ++ make 0 a) = None.
Proof.
  destruct (ngo (GRules true true true false) 2 ns0 ([GNew 7; GHand] ++ make 0 a)) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run _ 2 T _ ns0 n (NR0 _ _ _) E); apply Forall_app; split; [repeat constructor|apply made_of; assumption]|].
    clear Ta Tb. destruct Ha as [->| ->]; vm_compute in E; injection E as <-; repeat split; vm_compute; reflexivity.
  - exfalso. clear Ta Tb. destruct Ha as [->| ->]; vm_compute in E; discriminate E.
Qed.
End RUNS.
