(** REF-X06.  The life of a client connection, for every run of the connection
    machine and so for the client of [RefUser]: the order of its
    requests, writes, responses and closing is one [client_lifetime]
    accepts.  The closing is the machine's own step to [MClosed], which
    the programs take when they give the connection up: from then on
    nothing has to be added ([trace_closed]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFPipe HFClientConn HFAssoc HFClientRead HFServerConn HFH1Lifetime RefClient RefOutbound RefTransport RefUser.
Import ListNotations.
Local Abbreviation Began := HFH1Lifetime.Start.

(** ** What a step adds to the record *)
Definition heard k' (e : nat * response) :=
  Observed (snd e) :: match nth_error (c_sent k') (fst e) with
    | Some q => if is_final q (snd e) then [HFH1Lifetime.Complete q (snd e)] else []
    | None => [] end.
Definition said_marks k k' : list event :=
  map Began (skipn (length (c_sent k)) (c_sent k')) ++
  match skipn (length (c_out k)) (c_out k') with [] => [] | w => [WriteRequest w] end ++
  flat_map (heard k') (skipn (length (c_got k)) (c_got k')).
Definition over_mode m := match m with MClosed => true | _ => false end.
Definition ends k k' : list event :=
  (if over_mode (c_mode k') && negb (over_mode (c_mode k)) then [Closed] else []) ++
  match c_end k, c_end k' with EOpen, ELost => [Lost] | _, _ => [] end.
Definition marks k k' := said_marks k k' ++ ends k k'.
Inductive Trace c : cconn -> list event -> Prop :=
| T_new : Trace c cfresh []
| T_step k k' evs : Trace c k evs -> KStep c k k' -> Trace c k' (evs ++ marks k k').

Lemma skip_same {A} (l : list A) : skipn (length l) l = [].
Proof. apply skipn_all. Qed.
Lemma skip_new {A} (l m : list A) : skipn (length l) (l ++ m) = m.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

(** ** Order *)
Definition closing q r := peer_close r \/ (own q /\ is_final q r = true).
Definition orderly evs :=
  (forall pre r tail, evs = pre ++ Observed r :: tail -> peer_close r -> stopped tail) /\
  (forall pre q tail, evs = pre ++ Began q :: tail -> own q -> forall q', ~ In (Began q') tail) /\
  (forall pre q r tail, evs = pre ++ HFH1Lifetime.Complete q r :: tail -> closing q r -> stopped tail).
Lemma orderly_nil : orderly [].
Proof. split; [|split]; intros [|? ?]; discriminate. Qed.
Lemma snoc_split {A} (l pre tail : list A) e x : l ++ [e] = pre ++ x :: tail ->
  (tail = [] /\ e = x /\ l = pre) \/ exists t, tail = t ++ [e] /\ l = pre ++ x :: t.
Proof.
  intros E. destruct tail as [|y tail] using rev_ind.
  - left. apply app_inj_tail in E as [-> ->]. auto.
  - right. clear IHtail. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> ->]. eauto.
Qed.
Lemma stopped_snoc t e : stopped t -> ~ writing e -> stopped (t ++ [e]).
Proof. intros S N x I. apply in_app_iff in I as [I|[<-|[]]]; auto. Qed.
Lemma orderly_snoc evs e : orderly evs ->
  (writing e -> (forall r, In (Observed r) evs -> ~ peer_close r) /\ forall q r, In (HFH1Lifetime.Complete q r) evs -> ~ closing q r) ->
  (forall q q0, e = Began q -> In (Began q0) evs -> ~ own q0) -> orderly (evs ++ [e]).
Proof.
  intros (A & B & C) W S. split; [|split].
  - intros pre r tail E P. apply snoc_split in E as [(-> & _)|(t & -> & ->)]; [intros x []|].
    apply stopped_snoc; [eapply A; eauto|]. intros X. apply (proj1 (W X) r); [apply in_elt|exact P].
  - intros pre q tail E P. apply snoc_split in E as [(-> & _)|(t & -> & ->)]; [intros ? []|].
    intros q' I. apply in_app_iff in I as [I|[I|[]]]; [eapply B; eauto|].
    exact (S _ q I (in_elt _ _ _) P).
  - intros pre q r tail E P. apply snoc_split in E as [(-> & _)|(t & -> & ->)]; [intros x []|].
    apply stopped_snoc; [eapply C; eauto|]. intros X. apply (proj2 (W X) q r); [apply in_elt|exact P].
Qed.
Lemma orderly_quiet evs es : orderly evs -> stopped es -> orderly (evs ++ es).
Proof.
  revert evs. induction es as [|e es IH]; intros evs O S; [now rewrite app_nil_r|].
  change (evs ++ e :: es) with (evs ++ [e] ++ es). rewrite app_assoc. apply IH.
  - apply orderly_snoc; [exact O| |].
    + intros W. exact (False_ind _ (S e (or_introl eq_refl) W)).
    + intros q q0 -> _ _. apply (S (Began q)); [now left|left; eauto].
  - intros x I. apply S. now right.
Qed.
(** The program closes the connection when it is through with it. *)
Lemma orderly_life evs : orderly evs -> client_lifetime (evs ++ [Closed]).
Proof.
  intros (A & B & C). split; [|split].
  - intros pre r tail E P. apply snoc_split in E as [(-> & _)|(t & -> & ->)]; [intros x []|].
    apply stopped_snoc; [eapply A; eauto|]. intros [(? & ?)|(? & ?)]; discriminate.
  - intros pre q tail E P. apply snoc_split in E as [(-> & _)|(t & -> & ->)]; [intros ? []|].
    intros q' I. apply in_app_iff in I as [I|[I|[]]]; [eapply B; eauto|discriminate].
  - intros pre q r tail E P. apply snoc_split in E as [(-> & X & _)|(t & -> & ->)]; [discriminate|]. split.
    + apply stopped_snoc; [eapply C; eauto|]. intros [(? & ?)|(? & ?)]; discriminate.
    + left. apply in_app_iff. right. now left.
Qed.

(** ** The record of a run *)
Record recorded k evs : Prop := {
  re_order : orderly evs;
  re_heard : forall r, In (Observed r) evs -> exists i, In (i,r) (c_got k);
  re_began : forall q, In (Began q) evs -> In q (c_sent k);
  re_done : forall q r, In (HFH1Lifetime.Complete q r) evs ->
    exists i, In (i,r) (c_got k) /\ nth_error (c_sent k) i = Some q /\ is_final q r = true }.

Lemma still_reads c k evs : KInv c k -> recorded k evs -> reads k ->
  (forall r, In (Observed r) evs -> ~ peer_close r) /\ forall q r, In (HFH1Lifetime.Complete q r) evs -> ~ closing q r.
Proof.
  intros I R M. assert (H : forall i r, In (i,r) (c_got k) -> ~ peer_close r).
  { intros i r J P. destruct (ki_told _ _ I _ _ J P) as [X|X]; destruct M as [Y|Y]; congruence. }
  split; [intros r J; destruct (re_heard _ _ R _ J) as (i & K); eauto|].
  intros q r J. destruct (re_done _ _ R _ _ J) as (i & K & N & F). intros [P|[P _]]; [exact (H _ _ K P)|].
  pose proof (ki_final _ _ I _ _ _ K N F) as L.
  destruct (ki_over _ _ I _ _ N P L) as [X|X]; destruct M as [Y|Y]; congruence.
Qed.

Lemma keep_record k k' evs es : recorded k evs -> orderly (evs ++ es) ->
  (forall r, In (Observed r) es -> exists i, In (i,r) (c_got k')) ->
  (forall q, In (Began q) es -> In q (c_sent k')) ->
  (forall q r, In (HFH1Lifetime.Complete q r) es -> exists i, In (i,r) (c_got k') /\ nth_error (c_sent k') i = Some q /\ is_final q r = true) ->
  incl (c_got k) (c_got k') -> (exists qs, c_sent k' = c_sent k ++ qs) -> recorded k' (evs ++ es).
Proof.
  intros [O H B D] O' H' B' D' G (qs & S). constructor; [exact O'|..].
  - intros r I. apply in_app_iff in I as [I|I]; [destruct (H _ I); eauto|auto].
  - intros q I. apply in_app_iff in I as [I|I]; [rewrite S; apply in_app_iff; auto|auto].
  - intros q r I. apply in_app_iff in I as [I|I]; [|auto]. destruct (D _ _ I) as (i & A & N & F).
    exists i. split; [auto|]. split; [|exact F]. rewrite S, nth_error_app1; [exact N|].
    apply nth_error_Some. congruence.
Qed.
Lemma trace_run c k evs : Trace c k evs -> KRun c cfresh k.
Proof. induction 1; [constructor|eapply KR_step; eassumption]. Qed.

Lemma step_said c k k' evs : KRun c cfresh k -> recorded k evs -> KStep c k k' -> recorded k' (evs ++ said_marks k k').
Proof.
  intros T IH S. pose proof (krun_inv _ _ _ (cfresh_inv c) T) as I.
    pose proof (krun_inv _ _ _ (cfresh_inv c) (KR_step _ _ _ _ T S)) as I'.
    assert (Q : c_sent k' = c_sent k -> c_out k' = c_out k -> c_got k' = c_got k -> recorded k' (evs ++ said_marks k k')).
    { intros A B C. unfold said_marks. rewrite A, B, C, !skip_same. cbn [map flat_map List.app]. rewrite app_nil_r.
      destruct IH as [O H B0 D]. constructor; rewrite ?A, ?C; assumption. }
    assert (Hh : forall r, c_sent k' = c_sent k -> c_out k' = c_out k -> c_got k' = c_got k ++ [(c_owner k,r)] ->
      recorded k' (evs ++ said_marks k k')).
    { intros r A B C. unfold said_marks. rewrite A, B, C, !skip_same, skip_new. cbn [map flat_map List.app]. rewrite app_nil_r.
      unfold heard. cbn [fst snd]. rewrite A.
      apply (keep_record k); [exact IH| | | | |rewrite C; intros e E; apply in_app_iff; auto|exists []; now rewrite app_nil_r].
      - apply orderly_quiet; [exact (re_order _ _ IH)|]. intros e E.
        destruct E as [<-|E]; [intros [(? & ?)|(? & ?)]; discriminate|].
        destruct (nth_error _ _) as [q|]; [|destruct E]. destruct (is_final q r); [|destruct E].
        destruct E as [<-|[]]. intros [(? & ?)|(? & ?)]; discriminate.
      - intros r0 E. exists (c_owner k). rewrite C. apply in_app_iff. right. left. f_equal.
        destruct E as [E|E]; [congruence|]. destruct (nth_error _ _) as [q|]; [|destruct E].
        destruct (is_final q r); [|destruct E]. destruct E as [E|[]]. discriminate.
      - intros q0 E. destruct E as [E|E]; [discriminate|]. destruct (nth_error _ _) as [q|]; [|destruct E].
        destruct (is_final q r); [|destruct E]. destruct E as [E|[]]. discriminate.
      - intros q0 r0 E. destruct E as [E|E]; [discriminate|]. destruct (nth_error _ _) as [q|] eqn:N; [|destruct E].
        destruct (is_final q r) eqn:F; [|destruct E]. destruct E as [E|[]]. injection E as <- <-.
        exists (c_owner k). rewrite A, C. split; [apply in_app_iff; right; now left|auto]. }
    destruct S as [y E M|e E N|q u cl M L E O A W|v u R L|q os r x' kk R W Hs F|q os r x' kk R W Hs F|q os st x' R W Hs K|n R W Un N|M|];
      try (apply Q; reflexivity).
    + unfold said_marks. cbn [c_sent c_out c_got]. rewrite skip_new, !skip_same. cbn [map flat_map List.app].
      apply (keep_record k); [exact IH| |intros ? [?|[]]; discriminate| |intros ? ? [?|[]]; discriminate|apply incl_refl|eexists; reflexivity].
      * apply orderly_snoc; [exact (re_order _ _ IH)|intros _; apply (still_reads c k evs I IH); now left|].
        intros q1 q0 _ J Ow. apply (re_began _ _ IH) in J. apply In_nth_error in J as (i & J).
        exact (proj2 (ki_close _ _ I _ _ J Ow) M).
      * intros q1 [E1|[]]. injection E1 as <-. cbn [c_sent]. apply in_app_iff. right. now left.
    + unfold said_marks. cbn [c_sent c_out c_got]. rewrite skip_new, !skip_same. cbn [map flat_map List.app]. rewrite app_nil_r.
      assert (X : recorded (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k) (c_wait k) (c_got k) (c_out k ++ v) u (c_mode k)) evs).
      { destruct IH as [O H B D]. constructor; assumption. }
      destruct v as [|b v]; [rewrite (app_nil_r evs); exact X|].
      apply (keep_record k); [exact IH| |intros ? [?|[]]; discriminate|intros ? [?|[]]; discriminate|intros ? ? [?|[]]; discriminate|apply incl_refl|exists []; now rewrite app_nil_r].
      apply orderly_snoc; [exact (re_order _ _ IH)|intros _; exact (still_reads c k evs I IH R)|discriminate].
    + apply (Hh r); reflexivity.
    + apply (Hh r); reflexivity.
    + destruct (interim_up _ _); apply Q; reflexivity.
Qed.
Lemma ends_in k k' e : In e (ends k k') -> e = Closed \/ e = Lost.
Proof.
  unfold ends. intros I. apply in_app_iff in I as [I|I].
  - destruct (_ && _); [destruct I as [<-|[]]; auto|destruct I].
  - destruct (c_end k), (c_end k'); first [contradiction|destruct I as [<-|[]]; auto].
Qed.
Lemma ends_stopped k k' : stopped (ends k k').
Proof. intros e I. destruct (ends_in _ _ _ I) as [->| ->]; intros [(? & ?)|(? & ?)]; discriminate. Qed.
Theorem trace_recorded c k evs : Trace c k evs -> recorded k evs.
Proof.
  induction 1 as [|k k' evs T IH S].
  - constructor; try (intros; contradiction). apply orderly_nil.
  - unfold marks. rewrite app_assoc. pose proof (step_said _ _ _ _ (trace_run _ _ _ T) IH S) as [O H B D].
    assert (No : forall e, In e (ends k k') -> e = Closed \/ e = Lost) by apply ends_in.
    constructor.
    + apply orderly_quiet; [exact O|apply ends_stopped].
    + intros r I. apply in_app_iff in I as [I|I]; [auto|destruct (No _ I); discriminate].
    + intros q I. apply in_app_iff in I as [I|I]; [auto|destruct (No _ I); discriminate].
    + intros q r I. apply in_app_iff in I as [I|I]; [auto|destruct (No _ I); discriminate].
Qed.

(** Once the machine has closed, what it did is a whole life. *)
Lemma shut_quiet c k k' : KStep c k k' -> c_mode k = MClosed -> c_mode k' = MClosed /\ said_marks k k' = [].
Proof.
  intros S M. assert (N : ~ reads k) by (intros [E|E]; congruence).
  destruct S; try contradiction; try congruence; cbn [c_mode]; (split; [auto|]); unfold said_marks; cbn [c_sent c_out c_got]; now rewrite !skip_same.
Qed.
Theorem trace_closed c k evs : Trace c k evs -> c_mode k = MClosed -> client_lifetime evs.
Proof.
  intros T M. enough (X : exists a b, evs = a ++ Closed :: b /\ forall q r, ~ In (HFH1Lifetime.Complete q r) b).
  { destruct X as (a & b & -> & N). destruct (re_order _ _ (trace_recorded _ _ _ T)) as (A & B & C). split; [exact A|]. split; [exact B|].
    intros pre q r tail E P. split; [exact (C _ _ _ _ E P)|]. left. clear - E N. revert pre E. induction a as [|x a IH]; intros pre E.
    - destruct pre as [|y pre]; [discriminate|]. injection E as _ E. destruct (N q r). rewrite E. apply in_elt.
    - destruct pre as [|y pre]; injection E as _ E; [rewrite <- E; apply in_elt|exact (IH _ E)]. }
  induction T as [|k k' evs T IH S]; [discriminate|].
  assert (No : forall q r, ~ In (HFH1Lifetime.Complete q r) (ends k k')) by (intros q r I; destruct (ends_in _ _ _ I); discriminate).
  destruct (c_mode k) eqn:Mk.
  4: { exists (evs ++ said_marks k k'),(match c_end k, c_end k' with EOpen, ELost => [Lost] | _, _ => [] end). unfold marks, ends. rewrite M, Mk. cbn [over_mode negb andb app].
    split; [now rewrite <- app_assoc|]. intros q r I. destruct (c_end k), (c_end k'); first [contradiction|destruct I as [I|[]]; discriminate]. }
  3: { destruct (IH eq_refl) as (a & b & -> & N). destruct (shut_quiet _ _ _ S Mk) as [_ Q]. exists a,(b ++ ends k k'). unfold marks. rewrite Q. cbn [app].
    split; [now rewrite <- app_assoc|]. intros q r I. apply in_app_iff in I as [I|I]; [exact (N _ _ I)|exact (No _ _ I)]. }
  all: exists (evs ++ said_marks k k'),(match c_end k, c_end k' with EOpen, ELost => [Lost] | _, _ => [] end); unfold marks, ends; rewrite M, Mk; cbn [over_mode negb andb app];
    (split; [now rewrite <- app_assoc|]); intros q r I; destruct (c_end k), (c_end k'); first [contradiction|destruct I as [I|[]]; discriminate].
Qed.

Theorem trace_life c k evs : Trace c k evs -> client_lifetime (evs ++ [Closed]).
Proof. intros T. exact (orderly_life _ (re_order _ _ (trace_recorded _ _ _ T))). Qed.
(** Every run of the machine has such a record. *)
Lemma run_trace c k k' evs : Trace c k evs -> KRun c k k' -> exists more, Trace c k' (evs ++ more).
Proof.
  intros T. induction 1 as [|k1 k2 R (es & I) S]; [exists []; now rewrite app_nil_r|].
  eexists. rewrite app_assoc. eapply T_step; eassumption.
Qed.

(** ** For the client *)
(** The same for the program: one run, each step at the pace of the
    program ([HFPipe.PStep]), and the record of these very steps. *)
Inductive Lived c reg a b : cconn -> list event -> Prop :=
| L_new : Lived c reg a b cfresh []
| L_step k k' evs : Lived c reg a b k evs -> PStep c reg a b k k' -> Lived c reg a b k' (evs ++ marks k k').
Lemma lived_trace c reg a b k evs : Lived c reg a b k evs -> Trace c k evs.
Proof. induction 1 as [|k k' evs _ IH [S _]]; [constructor|now constructor]. Qed.
Lemma lived_run c reg a b k evs : Lived c reg a b k evs -> PRun c reg a b cfresh k.
Proof. induction 1 as [|k k' evs _ IH S]; [constructor|exact (PR_step _ _ _ _ _ _ _ IH S)]. Qed.
Lemma run_lived c reg a b k : PRun c reg a b cfresh k -> exists evs, Lived c reg a b k evs.
Proof. induction 1 as [|k1 k2 _ (evs & L) S]; [exists []; constructor|]. eexists. exact (L_step _ _ _ _ _ _ _ L S). Qed.
Theorem user_life xs serial hold u v : user_open xs serial hold = Some u -> URun u v ->
  exists evs, Lived ua (fun _ => None) false false (u_conn v) evs /\ PRun ua (fun _ => None) false false cfresh (u_conn v) /\
    client_lifetime (evs ++ [Closed]) /\ (c_mode (u_conn v) = MClosed -> client_lifetime evs).
Proof.
  intros O R. assert (E : u_conn u = cfresh).
  { unfold user_open in O. destruct hold, xs as [|x [|? ?]]; try discriminate; injection O as <-; reflexivity. }
  pose proof (user_paced _ _ R) as K. rewrite E in K. destruct (run_lived _ _ _ _ _ K) as (evs & L). pose proof (lived_trace _ _ _ _ _ _ L) as T.
  exists evs. split; [exact L|]. split; [exact K|]. split; [exact (trace_life _ _ _ T)|exact (trace_closed _ _ _ T)].
Qed.
(** Once the machine has closed nothing is left to do but close. *)
Theorem closed_finishes u : c_mode (u_conn u) = MClosed ->
  fst (user_next u) = Finished false \/ fst (user_next u) = Broken.
Proof.
  intros M. unfold user_next.
  assert (W : forall v, c_mode (u_conn v) = MClosed -> writable v = []) by (intros v V; unfold writable; now rewrite V).
  assert (G : forall ev, paced_client (u_conn u) ev = u_conn u).
  { intros ev. destruct ev; cbn [paced_client]; try (unfold client; now rewrite M).
    destruct (may_start _); [unfold client; now rewrite M|reflexivity]. }
  assert (V : fst (user_receive u) = Finished false \/ fst (user_receive u) = Broken).
  { unfold user_receive. destruct (u_fault u); [now right|]. destruct (c_wait _); [rewrite M; now left|].
    unfold guarded_poll. rewrite G. rewrite (proj2 (nth_error_None _ _) (Nat.le_refl _)). rewrite M. now right. }
  rewrite (W u M). destruct (u_todo u); [exact V|]. destruct (_ || _); [|exact V].
  cbv zeta. rewrite G, W by exact M. now right.
Qed.
