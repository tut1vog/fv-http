(** * RT-II: right and wrong gateways, as executions

    [RTRight]'s premises on concrete runs.

    | run | [CorrectProxy] | [CompleteExec] | HCC-X v0.1 |
    | [right_way], [in_pieces], [own_answer], [replaced] | yes | yes | safe, by [RTRight.right_safe] |
    | [crossed]: the two answers exchanged | no ([cp_relay]) | yes | violation |
    | [doubled]: the first answer given twice | no ([cp_relay]) | no: the second is not used | violation |
    | [sent_twice]: one request sent upstream twice | no ([cp_once]) | no: the second answer is not used | gap |
    | [two_slashes]: OPTIONS for //x, refused | yes | yes | gap: the target has no identity in HCC-X v0.1 |

    So the premises have instances, they exclude the wrong pairings, and
    neither follows from the other. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFUri HFSeq HFServerConn HFClientConn HFH2AuditSession RefH2Watch RefH2Run XOne XOneView XOneH1B XOneH1Ex XOneH2 XOneDec XTwo XTwoHF RTSys RTObs RTEx RTGen RTConv RTProxy RTRight.
From FvHttp Require HFH2State RefH2 RefH2Duo.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.

(** ** A test for the premises *)
Definition answer_eq (a b : list field * bytes) : {a = b} + {a <> b}.
Proof. repeat (decide equality; try apply Byte.byte_eq_dec). Defined.
Definition refused (a : list field * bytes) : bool := existsb (fun st => if answer_eq a (own_of (B "GET") st) then true else false) [501; 502].
Lemma refused_ok a : refused a = true -> refusal a.
Proof.
  unfold refused. rewrite existsb_exists. intros (st & I & H). destruct (answer_eq _ _) as [->|]; [|discriminate]. exists (B "GET"), st. split; [|reflexivity]. destruct I as [<-|[<-|[]]]; lia.
Qed.
Definition paired_in (t : list event) i n : bool := existsb (fun p => (fst p =? i) && (snd p =? n)) (fwd_pairs t).
Lemma paired_in_ok t i n : paired_in t i n = true -> In (i, n) (fwd_pairs t).
Proof. unfold paired_in. rewrite existsb_exists. intros ([a b] & I & H). apply andb_true_iff in H as [H1 H2]. apply Nat.eqb_eq in H1, H2. cbn in *. now subst. Qed.
Fixpoint each_once (l : list nat) : bool := match l with [] => true | i :: l => negb (existsb (Nat.eqb i) l) && each_once l end.
Lemma each_once_ok l : each_once l = true -> NoDup l.
Proof.
  induction l as [|i l IH]; cbn [each_once]; intros H; constructor; apply andb_true_iff in H as [H1 H2]; [|exact (IH H2)].
  intros I. apply negb_true_iff in H1. rewrite (proj2 (existsb_exists _ _)) in H1; [discriminate|]. exists i. split; [exact I|apply Nat.eqb_refl].
Qed.
Definition correct (t : list event) (y : core) : bool :=
  let own i := match slot (y_g y) i with Some (_, a) => refused a | None => false end in
  forallb (fun e => match e with ERelay i n => paired_in t i n | EReplace i n => paired_in t i n && own i | EOwn i => own i | _ => true end) t &&
  each_once (map fst (fwd_pairs t)).
Lemma correct_ok t y : correct t y = true -> CorrectProxy t y.
Proof.
  unfold correct. rewrite andb_true_iff, forallb_forall. intros [H N].
  constructor.
  - intros i n I. exact (paired_in_ok _ _ _ (H _ I)).
  - intros i n I. specialize (H _ I). cbn in H. apply andb_true_iff in H as [H _]. exact (paired_in_ok _ _ _ H).
  - exact (each_once_ok _ N).
  - intros i a [I|(n & I)] S; specialize (H _ I); cbn in H; rewrite S in H; [|apply andb_true_iff in H as [_ H]]; exact (refused_ok _ H).
Qed.
Definition none_left {A} (l : list A) : bool := match l with [] => true | _ => false end.
Lemma none_left_ok {A} (l : list A) : none_left l = true -> l = []. Proof. now destruct l. Qed.
Definition over (t : list event) (y : core) : bool :=
  match mux_next (y_c y) with H2Finished => true | _ => false end &&
  forallb (fun u => match whole (y_g y) (fst u), slot (y_g y) (fst u) with Some _, None => false | _, _ => true end) (half HFH2State.Remote (w_seen (watch_of (y_g y)))) &&
  forallb (fun p => existsb (fun e => match e with ERelay _ n | EReplace _ n => n =? snd p | _ => false end) t) (fwd_pairs t) &&
  none_left (k_left (g_dn (y_g y))) && none_left (c_wait (g_up (y_g y))).
Lemma over_ok t y : over t y = true -> CompleteExec t y.
Proof.
  unfold over. rewrite !andb_true_iff, !forallb_forall. intros [[[[H1 H2] H3] H4] H5]. constructor.
  - destruct (mux_next _); try discriminate H1. reflexivity.
  - intros i W S. assert (N : request_of HFH2Control.Server i (w_seen (watch_of (y_g y))) <> []) by (intros Q; apply W; unfold whole, asked; now rewrite Q).
    destruct (request_of HFH2Control.Server i (w_seen (watch_of (y_g y)))) as [|u z] eqn:Q; [now destruct N|]. destruct (project_in _ _ _ _ Q) as (e & I). specialize (H2 _ I). cbn [fst] in H2. rewrite S in H2.
    destruct (whole (y_g y) i); [discriminate H2|now destruct W].
  - intros i n I. specialize (H3 _ I). apply existsb_exists in H3 as (e & Ie & H3). destruct e; try discriminate; apply Nat.eqb_eq in H3; cbn in H3; subst; eauto.
  - now apply none_left_ok.
  - now apply none_left_ok.
Qed.

(** ** Runs of a right gateway, to the end *)
Definition known (jobs : list job) : bool := forallb (fun j => let '(m, _, p, _) := j in negb (slashes m p)) jobs.
Lemma known_ok jobs : known jobs = true -> known_targets jobs.
Proof. unfold known. rewrite forallb_forall. intros H m a p b I. specialize (H _ I). cbn in H. now apply negb_true_iff in H. Qed.
(** The run exists, meets both premises, and is safe because of that. *)
Definition instance (jobs : list job) (r : option (list event * core)) : Prop :=
  exists t y, r = Some (t, y) /\ Exec jobs t y /\ CorrectProxy t y /\ CompleteExec t y /\ TSafe J21 (observed_as t y).
Definition both_hold (r : option (list event * core)) : bool := match r with Some (t, y) => correct t y && over t y | None => false end.
Lemma instance_of jobs fuel d ds : known jobs = true -> both_hold (go_on jobs fuel d ds) = true -> instance jobs (go_on jobs fuel d ds).
Proof.
  intros K H. destruct (go_on jobs fuel d ds) as [[t y]|] eqn:G; [|discriminate H]. cbn [both_hold] in H. apply andb_true_iff in H as [H1 H2]. apply correct_ok in H1. apply over_ok in H2. pose proof (go_on_exec _ _ _ _ _ _ G) as X.
  exists t, y. split; [reflexivity|]. split; [exact X|]. split; [exact H1|]. split; [exact H2|]. exact (right_safe _ _ _ (known_ok _ K) X H1 H2).
Qed.
Theorem right_way_instance : instance twice right_way.
Proof. apply instance_of; vm_compute; reflexivity. Qed.
Theorem in_pieces_instance : instance twice in_pieces.
Proof. apply instance_of; vm_compute; reflexivity. Qed.
Theorem replaced_instance : instance [get (B "/chunk")] replaced.
Proof. apply instance_of; vm_compute; reflexivity. Qed.
Theorem own_instance : instance [(B "PUT", B "a", B "/", B "x")] own_answer.
Proof. apply instance_of; vm_compute; reflexivity. Qed.

(** ** Wrong pairings do not meet the premise *)
Definition outcome (jobs : list job) (r : option (list event * core)) (P : list event -> core -> Prop) : Prop := exists t y, r = Some (t, y) /\ Exec jobs t y /\ P t y.
Lemma outcome_of jobs fuel d ds (f : list event -> core -> bool) (P : list event -> core -> Prop) :
  match go_on jobs fuel d ds with Some (t, y) => f t y | None => false end = true -> (forall t y, go_on jobs fuel d ds = Some (t, y) -> Exec jobs t y -> f t y = true -> P t y) -> outcome jobs (go_on jobs fuel d ds) P.
Proof. intros H K. destruct (go_on jobs fuel d ds) as [[t y]|] eqn:G; [|discriminate H]. exists t, y. pose proof (go_on_exec _ _ _ _ _ _ G) as X. auto. Qed.
Definition relayed_wrong (t : list event) : bool := existsb (fun e => match e with ERelay i n => negb (paired_in t i n) | _ => false end) t.
Lemma paired_in_yes t i n : In (i, n) (fwd_pairs t) -> paired_in t i n = true.
Proof. intros I. apply existsb_exists. exists (i, n). split; [exact I|]. cbn. now rewrite !Nat.eqb_refl. Qed.
Lemma relayed_wrong_ok t y : relayed_wrong t = true -> ~ Paired t /\ ~ CorrectProxy t y.
Proof.
  intros H. assert (N : ~ Paired t).
  { intros P. apply existsb_exists in H as (e & I & H). destruct e; try discriminate H. rewrite (paired_in_yes _ _ _ (P _ _ I)) in H. discriminate H. }
  split; [exact N|]. intros C. exact (N (cp_relay _ _ C)).
Qed.
(** Finished, and wrong: [CompleteExec] does not cover for [CorrectProxy]. *)
Theorem crossed_not_right : outcome twice crossed (fun t y => ~ CorrectProxy t y /\ CompleteExec t y).
Proof.
  apply (outcome_of _ _ _ _ (fun t y => relayed_wrong t && over t y)); [vm_compute; reflexivity|]. intros t y _ _ H. apply andb_true_iff in H as [H1 H2]. split; [exact (proj2 (relayed_wrong_ok _ _ H1))|exact (over_ok _ _ H2)].
Qed.
Definition unused (t : list event) : bool := existsb (fun p => negb (existsb (fun e => match e with ERelay _ n | EReplace _ n => n =? snd p | _ => false end) t)) (fwd_pairs t).
Lemma unused_ok t y : unused t = true -> ~ CompleteExec t y.
Proof.
  intros H E. apply existsb_exists in H as ([i n] & I & H). apply negb_true_iff in H. assert (Y : existsb (fun e => match e with ERelay _ m | EReplace _ m => m =? n | _ => false end) t = true); [|cbn in H; congruence].
  apply existsb_exists. destruct (ce_used _ _ E _ _ I) as (k & [R|R]); eexists; (split; [exact R|apply Nat.eqb_refl]).
Qed.
Theorem doubled_not_right : outcome twice doubled (fun t y => ~ CorrectProxy t y /\ ~ CompleteExec t y).
Proof.
  apply (outcome_of _ _ _ _ (fun t y => relayed_wrong t && unused t)); [vm_compute; reflexivity|]. intros t y _ _ H. apply andb_true_iff in H as [H1 H2]. split; [exact (proj2 (relayed_wrong_ok _ _ H1))|exact (unused_ok _ _ H2)].
Qed.

(** ** [Paired] is less than [CorrectProxy]
    One request sent upstream twice, and answered with the first of the
    two responses.  Every relay is paired, so there is no conflict of
    association; but the origin served the request twice, and the second
    response went nowhere. *)
Definition one := [get (B "/")].
Definition sent_twice := go_on one 200 65536 [GFwd 1; GFwd 1; GRelay 1 0].
Definition pairs_right (t : list event) : bool := forallb (fun e => match e with ERelay i n => paired_in t i n | _ => true end) t.
Lemma pairs_right_ok t : pairs_right t = true -> Paired t.
Proof. unfold pairs_right. rewrite forallb_forall. intros H i n I. exact (paired_in_ok _ _ _ (H _ I)). Qed.
Definition o_twice := Eval vm_compute in seen_as sent_twice.
Lemma twice_shape : TGap J21 o_twice.
Proof.
  assert (A : JSafe x1p (ta o_twice)) by hop_one. assert (Bb : JSafe h1p (tb o_twice)) by hop_two.
  split; [well A Bb|]. split.
  - intros [[H|H]|[H|[H|[H|[H|[H|[H|H]]]]]]]; [exact (proj1 (proj2 A) H)|exact (proj1 (proj2 Bb) H)|revert H; no_convq|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
  - intros (_ & _ & _ & _ & _ & _ & _ & D). destruct (D _ ltac:(vm_compute; right; left; reflexivity) ltac:(reflexivity) (0, 1) ltac:(reflexivity)) as [(y & Y & I)|[I|(I & _)]]; [|destruct I|destruct I].
    vm_compute in Y. inl2; clean. cbn in I. inl2; clean.
Qed.
Theorem paired_not_right : outcome one sent_twice (fun t y => Paired t /\ ~ CorrectProxy t y /\ ~ CompleteExec t y /\ TGap J21 (observed_as t y)).
Proof.
  apply (outcome_of _ _ _ _ (fun t y => pairs_right t && negb (each_once (map fst (fwd_pairs t))) && unused t)); [vm_compute; reflexivity|]. intros t y G _ H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  split; [exact (pairs_right_ok _ H1)|]. split; [|split; [exact (unused_ok _ _ H3)|]].
  - intros C. pose proof (cp_once _ _ C) as N. apply negb_true_iff in H2. enough (Y : each_once (map fst (fwd_pairs t)) = true) by congruence.
    clear -N. induction N as [|i l N _ IH]; [reflexivity|]. cbn [each_once]. rewrite IH, andb_true_r. apply negb_true_iff. destruct (existsb _ _) eqn:Z; [|reflexivity]. apply existsb_exists in Z as (j & J & Z). apply Nat.eqb_eq in Z as <-. contradiction.
  - assert (S : seen_as (Some (t, y)) = o_twice) by (rewrite <- G; vm_compute; reflexivity). cbn [seen_as] in S. rewrite S. exact twice_shape.
Qed.

(** ** Why the client's targets are restricted
    The client's program sends OPTIONS for //x, the gateway refuses it:
    both premises hold and the execution is over.  HCC-X v0.1 takes the
    target for one without an identity, and calls no exchange with such a
    target complete. *)
Definition slashed : list job := [(B "OPTIONS", B "a", B "//x", [])].
Definition two_slashes := go_on slashed 200 65536 [GOwn 1 501].
Definition o_slashes := Eval vm_compute in seen_as two_slashes.
Theorem two_slashes_gap : outcome slashed two_slashes (fun t y => CorrectProxy t y /\ CompleteExec t y /\ TGap J21 (observed_as t y)).
Proof.
  apply (outcome_of _ _ _ _ (fun t y => correct t y && over t y)); [vm_compute; reflexivity|]. intros t y G X H. apply andb_true_iff in H as [H1 H2]. apply correct_ok in H1. apply over_ok in H2.
  split; [exact H1|]. split; [exact H2|]. destruct (right_consistent _ _ _ X H1) as [W N]. split; [exact W|]. split; [exact N|].
  assert (S : seen_as (Some (t, y)) = o_slashes) by (rewrite <- G; vm_compute; reflexivity). cbn [seen_as] in S. rewrite S. intros [[Ev _] _]. destruct Ev as (_ & _ & _ & _ & _ & _ & _ & [Fu _] & _).
  destruct (Fu _ ltac:(vm_compute; left; reflexivity)) as (_ & T & _). destruct (T eq_refl) as (u & x & E1 & E2 & E3). vm_compute in E1. injection E1 as <-. discriminate E2.
Qed.

(** ** What is seen of the two connections does not decide
    [D] may use the state of both ends of both connections, with every
    octet sent and read, the frames, the messages and what is left to
    send, and HCC-X's observation of each hop.  Whatever it is, it gives the
    same answer on a safe execution and on a violation.  Nothing is said of
    a judge that sees more: the time of the octets, the gateway's own
    record, or other evidence. *)
Theorem hops_do_not_tell : exists t y t' y', Exec twice t y /\ Exec twice t' y' /\ TSafe J21 (observed_as t y) /\ TViol J21 (observed_as t' y') /\
  forall (A : Type) (D : mux -> link -> cconn -> sconn -> @obs view1 -> hobs -> A),
    D (y_c y) (g_dn (y_g y)) (g_up (y_g y)) (y_o y) (hopA y) (hopB t y) = D (y_c y') (g_dn (y_g y')) (g_up (y_g y')) (y_o y') (hopA y') (hopB t' y').
Proof.
  destruct same_octets as (t & y & t' & y' & X & X' & E1 & E2 & E3 & E4 & E5 & E6 & S & V). exists t, y, t', y'. do 4 (split; [assumption|]). intros A D. cbn [observed_as ta tb] in E5, E6. now rewrite E1, E2, E3, E4, E5, E6.
Qed.
Corollary no_judge_of_hops : ~ exists D : mux -> link -> cconn -> sconn -> @obs view1 -> hobs -> bool, forall t y, Exec twice t y ->
  let d := D (y_c y) (g_dn (y_g y)) (g_up (y_g y)) (y_o y) (hopA y) (hopB t y) in
  (TSafe J21 (observed_as t y) -> d = true) /\ (TViol J21 (observed_as t y) -> d = false).
Proof.
  intros (D & H). destruct hops_do_not_tell as (t & y & t' & y' & X & X' & S & V & E). pose proof (proj1 (H _ _ X) S) as A. pose proof (proj2 (H _ _ X') V) as B0. cbv zeta in A, B0. rewrite E in A. congruence.
Qed.

(** ** In the middle of a message
    [walk]: [n] steps, transport first and the next decision when nothing
    moves. *)
Fixpoint walk (n d : nat) (ds : list move) (t : list event) (y : core) : option (list event * core) :=
  match n with 0 => Some (t, y) | S n =>
    match first_step (flows d y) y with
    | Some (y', es) => walk n d ds (t ++ es) y'
    | None => match ds with [] => Some (t, y) | m :: ds => match step m y with Some (y', es) => walk n d ds (t ++ es) y' | None => None end end end end.
Lemma walk_exec jobs d : forall n ds t y t' y', Exec jobs t y -> walk n d ds t y = Some (t', y') -> Exec jobs t' y'.
Proof.
  induction n as [|n IH]; intros ds t y t' y' X H; cbn [walk] in H; [injection H as <- <-; exact X|].
  destruct (first_step _ _) as [[z es]|] eqn:F; [apply first_step_ok in F as [m F]; exact (IH _ _ _ _ _ (X_step _ _ _ _ _ _ X F) H)|].
  destruct ds as [|m ds]; [injection H as <- <-; exact X|]. destruct (step m y) as [[z es]|] eqn:S; [|discriminate H]. exact (IH _ _ _ _ _ (X_step _ _ _ _ _ _ X S) H).
Qed.
Definition walk_on (jobs : list job) n d ds := match start jobs with Some y => walk n d ds [] y | None => None end.
Lemma walk_on_exec jobs n d ds t y : walk_on jobs n d ds = Some (t, y) -> Exec jobs t y.
Proof. unfold walk_on. destruct (start jobs) as [z|] eqn:S; [|discriminate]. exact (walk_exec _ _ _ _ _ _ _ _ (X_start _ _ S)). Qed.
Definition begun_only (l : list observation) (d : HFH2State.direction) : bool := existsb (fun x => negb (done_on l d (fst x))) (half d l).
Lemma begun_only_ok l d : begun_only l d = true -> in_progress l d.
Proof. intros H. apply existsb_exists in H as ([i e] & I & H). exists i, e. split; [exact I|]. now apply negb_true_iff in H. Qed.
(** The four flags of hop A: the requests as the client wrote and the
    gateway read them, the responses as the gateway wrote and the client
    read them. *)
Definition flags (y : core) := (wc (rqs (hopA y)), rc (rqs (hopA y)), wc (rsp (hopA y)), rc (rsp (hopA y))).
Definition post := [(B "POST", B "a", B "/", B "hello")].
(** The client has sent its whole request; the gateway has read the head
    and not yet all of the content.  An observation that takes a message
    for read at its head would call this a violation: the request read is
    not the one written. *)
Definition half_sent := walk_on post 50 7 [].
Theorem half_way : outcome post half_sent (fun t y =>
  done_on (cl_seen y) HFH2State.Local 1 = true /\ in_progress (gw_seen y) HFH2State.Local /\ flags y = (true, false, false, true) /\ TGap J21 (observed_as t y)).
Proof.
  assert (H : match half_sent with Some (t, y) => correct t y && done_on (cl_seen y) HFH2State.Local 1 && begun_only (gw_seen y) HFH2State.Local | None => false end = true) by (vm_compute; reflexivity).
  assert (Fl : match half_sent with Some (_, y) => flags y = (true, false, false, true) | None => True end) by (vm_compute; reflexivity).
  assert (X : forall t y, half_sent = Some (t, y) -> Exec post t y) by exact (walk_on_exec post 50 7 []). destruct half_sent as [[t y]|]; [|discriminate H]. specialize (X _ _ eq_refl). rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3]. apply begun_only_ok in H3.
  exists t, y. split; [reflexivity|]. split; [exact X|]. split; [exact H2|]. split; [exact H3|]. split; [exact Fl|]. exact (partial_gap _ _ _ _ X (correct_ok _ _ H1) (or_intror H3)).
Qed.
(** The other direction: the gateway has written its whole response, the
    client has read a part of it.  The request is over at both ends, and
    of the four flags only the client's reading is open. *)
Definition half_answered := walk_on post 104 7 [GFwd 1; GRelay 1 0].
Theorem half_way_back : outcome post half_answered (fun t y =>
  done_on (gw_seen y) HFH2State.Remote 1 = true /\ in_progress (cl_seen y) HFH2State.Remote /\ flags y = (true, true, true, false) /\ TGap J21 (observed_as t y)).
Proof.
  assert (H : match half_answered with Some (t, y) => correct t y && done_on (gw_seen y) HFH2State.Remote 1 && begun_only (cl_seen y) HFH2State.Remote | None => false end = true) by (vm_compute; reflexivity).
  assert (Fl : match half_answered with Some (_, y) => flags y = (true, true, true, false) | None => True end) by (vm_compute; reflexivity).
  assert (X : forall t y, half_answered = Some (t, y) -> Exec post t y) by exact (walk_on_exec post 104 7 [GFwd 1; GRelay 1 0]). destruct half_answered as [[t y]|]; [|discriminate H]. specialize (X _ _ eq_refl). rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3]. apply begun_only_ok in H3.
  exists t, y. split; [reflexivity|]. split; [exact X|]. split; [exact H2|]. split; [exact H3|]. split; [exact Fl|]. exact (partial_gap _ _ _ _ X (correct_ok _ _ H1) (or_introl H3)).
Qed.
