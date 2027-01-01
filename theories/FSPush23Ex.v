(** * FS-VI-A: the candidate for SD 2.3, and the rules on server push, on
      connections that are computed

    - [full_there]: [SKH2PushEx.push_c] keeps every rule of
      [FSH2Push.PushConf21], all its content is used, and nothing is wrong;
    - [off_in_flight]: the client has said ENABLE_PUSH=0, and takes a promise
      that the server made before it knew.  Both ends conform;
    - [off_refused]: one that comes after the acknowledgement: the events
      of the client are as [PEndConf] asks, and it has broken
      [Refuses].  The server does not conform;
    - [bye_promise], [bye_headers]: the two readings of "open" after GOAWAY,
      neither within the other, both within [PConf];
    - [bad_promise]: a promise of a POST: within [PConf], and no rule on
      messages has it;
    - [early_content]: the response is made, then promised, then sent: by
      every rule, [Safe23], and a desync in the earlier reading;
    - [told_apart]: two executions that SD 2.2 has for the same once the uses
      it cannot hold are left out, and safe; the candidate has one of them
      for a desync;
    - [clash_there]: on a connection that does not conform, where the
      server promises the client's own stream, SD 2.2 has a desync that the
      candidate has not.  So [Distinct] is needed.

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx FSH2Push FSPush23.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack TRSides FSJoinState.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).
Local Abbreviation base := HFH2Fields.base.
Local Abbreviation known := (fun _ : endpoint => gets_).

(** ** Rules on what came before, computed *)
Fixpoint scan (f : list iev -> iev -> bool) (a l : list iev) : bool := match l with [] => true | e :: l => f a e && scan f (a ++ [e]) l end.
Lemma scan_ok f l : forall a0, scan f a0 l = true -> forall a e b, l = a ++ e :: b -> f (a0 ++ a) e = true.
Proof.
  induction l as [|x l IH]; intros a0 S a e b E; [destruct a; discriminate E|]. cbn in S. apply andb_true_iff in S as [S1 S2]. destruct a as [|y a]; injection E as -> E; [now rewrite app_nil_r|]. specialize (IH _ S2 _ _ _ E). now rewrite <- app_assoc in IH.
Qed.
Lemma scan_no f l : forall a0, scan f a0 l = false -> exists a e b, l = a ++ e :: b /\ f (a0 ++ a) e = false.
Proof.
  induction l as [|x l IH]; intros a0 S; [discriminate S|]. cbn in S. apply andb_false_iff in S as [S|S]; [exists [], x, l; split; [reflexivity|now rewrite app_nil_r]|]. destruct (IH _ S) as (a & e & b & -> & F). exists (x :: a), e, b. split; [reflexivity|]. now rewrite <- app_assoc in F.
Qed.
Definition byeb (l : list iev) : bool := existsb (fun e => match e with IRead Server _ (Some (_, Bye _)) _ => true | _ => false end) l.
Lemma byeb_is l : byeb l = true <-> Told_bye l.
Proof.
  split.
  - intros H. apply existsb_exists in H as (e & I & H). destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try discriminate H. destruct w; [discriminate H|]. destruct x as [[i [y| |g]]|]; try discriminate H. now exists tx, i, g, kp.
  - intros (tx & i & g & kp & I). apply existsb_exists. eexists. split; [exact I|reflexivity].
Qed.
Definition by_promise (a : list iev) (e : iev) : bool := negb (opens_promise e && byeb a).
Definition head_of (e : iev) : option nat := match e with ISay Server txt _ => match cut txt with Some (h, _) => if (HFH2Envelope.kind h =? 1)%Z then Some (Z.to_nat (HFH2Envelope.sid h)) else None | None => None end | _ => None end.
Lemma head_is q e : head_on q e = true <-> head_of e = Some q.
Proof.
  unfold head_on, head_of. destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try (split; discriminate). destruct w; [split; discriminate|]. destruct (cut tx) as [[h pl]|]; [|split; discriminate]. destruct (_ =? 1)%Z; cbn [andb]; [|split; discriminate]. rewrite Nat.eqb_eq. split; [now intros ->|now intros [= ->]].
Qed.
Definition by_headers (a : list iev) (e : iev) : bool := match head_of e with Some q => negb (promisedb q a && forallb (fun e' => negb (head_on q e')) a && byeb a) | None => true end.
Theorem halts_is o l : scan (match o with ByPromise => by_promise | ByHeaders => by_headers end) [] l = true <-> Halts o l.
Proof.
  destruct o; split.
  - intros S a e b E O B. pose proof (scan_ok _ _ _ S _ _ _ E) as F. cbn in F. unfold by_promise in F. apply byeb_is in B. rewrite O, B in F. discriminate F.
  - intros H. destruct (scan _ _ _) eqn:S; [reflexivity|]. apply scan_no in S as (a & e & b & E & F). cbn in F. unfold by_promise in F. apply negb_false_iff, andb_true_iff in F as [O B]. apply byeb_is in B. destruct (H _ _ _ E O B).
  - intros S a e b q E Hq P N B. pose proof (scan_ok _ _ _ S _ _ _ E) as F. cbn in F. unfold by_headers in F. apply head_is in Hq. rewrite Hq in F. apply promisedb_is in P. apply byeb_is in B. rewrite P, B, andb_true_r in F. cbn [andb] in F. apply negb_true_iff in F.
    rewrite (proj2 (forallb_forall _ _)) in F; [discriminate F|]. intros e' I. now rewrite (N _ I).
  - intros H. destruct (scan _ _ _) eqn:S; [reflexivity|]. apply scan_no in S as (a & e & b & E & F). cbn in F. unfold by_headers in F. destruct (head_of e) as [q|] eqn:Hq; [|discriminate F]. apply negb_false_iff, andb_true_iff in F as [F B]. apply andb_true_iff in F as [P N].
    apply promisedb_is in P. apply byeb_is in B. rewrite forallb_forall in N. destruct (H _ _ _ q E (proj2 (head_is _ _) Hq) P (fun e' I => proj1 (negb_true_iff _) (N e' I)) B).
Qed.
Definition offb (l : list iev) : bool := let s := sets_of (isaid Client l) in let n := acks_of (iread Client l) in forallb (fun k => negb (pushes (firstn k s))) (seq n (S (List.length s) - n)).
Lemma offb_ok l : offb l = true -> Off l.
Proof. intros H k L. unfold offb in H. rewrite forallb_forall in H. apply negb_true_iff, H, in_seq. lia. Qed.

(** ** Connections *)
Definition no_push : bytes := frame_ 4 0 0 (map o [0; 2; 0; 0; 0; 0]).
Definition asked_ := hello_ ++ passes Client (HFXH2Ex.head_ 1 5 (HFXH2Ex.get_ ++ auth (B "a"))).
Definition vow_ := promise_ 1 2 (HFXH2Ex.get_ ++ auth (B "a")).
Definition reply_ i text := passes Server (HFXH2Ex.head_ i 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ i 1 text).
Definition sent_ (w : endpoint) (text : bytes) : list move := [Says_ w text; Goes_ w (List.length text)].
Definition flight_moves := asked_ ++ sent_ Server vow_ ++ sent_ Client no_push ++ [Reads_ Client vow_; Reads_ Server no_push] ++ passes Server acks_ ++ reply_ 1 (B "page") ++ reply_ 2 (B "css").
Definition deaf_moves := asked_ ++ passes Client no_push ++ passes Server acks_ ++ passes Server vow_.
Definition bye_promise_moves := asked_ ++ passes Client (bye_ 0) ++ passes Server vow_ ++ reply_ 1 (B "page").
Definition bye_headers_moves := asked_ ++ passes Server vow_ ++ passes Client (bye_ 2) ++ reply_ 1 (B "page") ++ reply_ 2 (B "css").
Definition bad_moves := asked_ ++ passes Server (promise_ 1 2 (HFXH2Ex.post_ ++ auth (B "a"))) ++ reply_ 1 (B "page").
Definition flight_c : list iev := Eval vm_compute in trace_ flight_moves.
Definition deaf_c : list iev := Eval vm_compute in trace_ deaf_moves.
Definition bye_promise_c : list iev := Eval vm_compute in trace_ bye_promise_moves.
Definition bye_headers_c : list iev := Eval vm_compute in trace_ bye_headers_moves.
Definition bad_c : list iev := Eval vm_compute in trace_ bad_moves.
Lemma flight_is : flight_c = trace_ flight_moves. Proof. vm_compute. reflexivity. Qed.
Lemma deaf_is : deaf_c = trace_ deaf_moves. Proof. vm_compute. reflexivity. Qed.
Lemma bye_promise_is : bye_promise_c = trace_ bye_promise_moves. Proof. vm_compute. reflexivity. Qed.
Lemma bye_headers_is : bye_headers_c = trace_ bye_headers_moves. Proof. vm_compute. reflexivity. Qed.
Lemma bad_is : bad_c = trace_ bad_moves. Proof. vm_compute. reflexivity. Qed.

(** *** SETTINGS *)
Theorem off_in_flight v r : PConf v r lims tops flight_c /\ Refuses flight_c /\ exists a e b, flight_c = a ++ e :: b /\ takes_promise e = true /\ pushes (sets_of (isaid Client a)) = false.
Proof.
  assert (C : PConf v r lims tops flight_c) by (rewrite flight_is; apply pconf_there; [vm_compute; discriminate|]; intros who; destruct who, (v _), (r _); vm_compute; reflexivity).
  split; [exact C|]. split; [exact (never_off _ _ _ _ _ C)|]. destruct (scan_no (fun a e => negb (takes_promise e && negb (pushes (sets_of (isaid Client a))))) flight_c []) as (a & e & b & E & F); [vm_compute; reflexivity|].
  apply negb_false_iff, andb_true_iff in F as [F1 F2]. apply negb_true_iff in F2. now exists a, e, b.
Qed.
Theorem off_refused v r : (exists s, IRun deaf_c s) /\ PEndConf v r lim HFXH2Ex.top Client (FSH2Local.own Client deaf_c) /\ ~ Refuses deaf_c /\ forall v' r' pol limit, ~ PConf v' r' pol limit deaf_c.
Proof.
  destruct (moves_both deaf_moves [] start_ deaf_c) as (s & R & Be); [split; [constructor|intros []; constructor]|vm_compute; reflexivity|]. cbn [app] in R, Be.
  assert (N : ~ Refuses deaf_c).
  { destruct (scan_no (fun a e => negb (takes_promise e && offb a)) deaf_c []) as (a & e & b & E & F); [vm_compute; reflexivity|]. apply negb_false_iff, andb_true_iff in F as [F1 F2]. intros H. exact (H _ _ _ E F1 (offb_ok _ F2)). }
  split; [now exists (d_i s)|]. split; [|split; [exact N|intros v' r' pol limit C; exact (N (never_off _ _ _ _ _ C))]].
  split; [exists (d_of s Client); now apply pbehaves_own|]. destruct v, r; vm_compute; auto.
Qed.

(** *** GOAWAY *)
Theorem bye_promise v r : PConf v r lims tops bye_promise_c /\ ~ Halts ByPromise bye_promise_c /\ Halts ByHeaders bye_promise_c.
Proof.
  split; [rewrite bye_promise_is; apply pconf_there; [vm_compute; discriminate|]; intros who; destruct who, (v _), (r _); vm_compute; reflexivity|]. rewrite <- !halts_is. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.
Theorem bye_headers v r : PConf v r lims tops bye_headers_c /\ Halts ByPromise bye_headers_c /\ ~ Halts ByHeaders bye_headers_c.
Proof.
  split; [rewrite bye_headers_is; apply pconf_there; [vm_compute; discriminate|]; intros who; destruct who, (v _), (r _); vm_compute; reflexivity|]. rewrite <- !halts_is. split; [vm_compute; reflexivity|vm_compute; discriminate].
Qed.

(** *** Messages *)
Theorem bad_promise v r : PConf v r lims tops bad_c /\ forall c, ~ Promises c gets_ bad_c.
Proof.
  split; [rewrite bad_is; apply pconf_there; [vm_compute; discriminate|]; intros who; destruct who, (v _), (r _); vm_compute; reflexivity|].
  intros c H. destruct (proms bad_c) as [|[[i q] fs] l] eqn:P; [vm_compute in P; discriminate P|]. assert (I : In (i, q, fs) (proms bad_c)) by (rewrite P; now left). apply in_flat_map in I as (e & I & J).
  destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try destruct J. destruct w; [destruct J|]. destruct x as [[i' [[[f|q'] fs'|f d z|]| |g]]|]; try contradiction J. destruct J as [J|[]]. injection J as -> -> ->.
  specialize (H _ _ _ _ I). assert (M : field_values (B ":method") fs = [B "POST"]) by (vm_compute in P; injection P as _ _ <- _; vm_compute; reflexivity). destruct (known_safe _ _ _ _ H M) as [X _]. cbn in X. discriminate X.
Qed.

(** ** Executions *)
Theorem push_rules o : Rules base known o push_c.
Proof.
  destruct push_messages as (A & B & C & D). split; [split; [exact (never_off (fun _ => LShould) (fun _ => Lit) lims tops _ (push_conf _ _))|exact C]|]. split; [apply halts_is; destruct o; vm_compute; reflexivity|]. auto.
Qed.
Lemma push_heeds rt : conn rt = push_c -> Heeds base gets_ rt.
Proof.
  intros E i q txt fs kp I N. exfalso. apply N. rewrite E in I. destruct (read_in _ _ _ _ _ I (pconf_consistent _ _ _ _ _ (push_conf (fun _ => LShould) (fun _ => Lit)) Client)) as (txt' & J). exact (proj1 push_messages _ _ _ _ J).
Qed.
Lemma push_full o v r rt : PConf21 v r lims tops rt -> conn rt = push_c -> PushConf21 base known o v r lims tops rt.
Proof. intros C E. split; [exact C|]. rewrite E. split; [apply push_rules|now apply push_heeds]. Qed.
Theorem full_there o v r : PushConf21 base known o v r lims tops normal_ /\ Takes normal_ 43 1 /\ Takes normal_ 87 2 /\ Takes normal_ 88 3 /\ There push_c (By_promise 2) /\ Safe23 normal_.
Proof.
  destruct (push_normal v r) as (C & E & _ & _ & _ & P & _ & T1 & T2 & T3 & S). split; [exact (push_full _ _ _ _ C E)|]. repeat (split; [assumption|]). split; [|exact (S false normal_ [] (eq_sym (app_nil_r _)))].
  destruct P as (i & P). exact (proj1 (promise_own _ _ _ _ _ _ _ (push_conf v r) P)).
Qed.
Theorem early_content o v r : PushConf21 base known o v r lims tops before_ /\ Premature before_ /\ PDesync true before_ /\ Safe23 before_.
Proof.
  destruct (push_before v r) as (C & E & _ & _ & _ & _ & _ & D & S). pose proof (S before_ [] (eq_sym (app_nil_r _))) as Sf. split; [exact (push_full _ _ _ _ C E)|]. split; [|split; [exact D|exact Sf]].
  destruct C as ((s & R) & _). destruct (proj1 (two_readings _ _ R) D) as [V|P]; [destruct (proj1 Sf V)|exact P].
Qed.
(** The content of stream 1 for the promised request, and that of stream 2. *)
Definition swapped_ := put_ in_time (use 43 66 2).
Definition proper_ := put_ in_time (use 66 88 2).
Theorem told_apart o v r : PushConf21 base known o v r lims tops swapped_ /\ PushConf21 base known o v r lims tops proper_ /\ erase swapped_ = erase proper_ /\ (exists s, RRun (erase proper_) s) /\ Safe22 (erase proper_) /\ Viol23 swapped_ /\ Safe23 proper_.
Proof.
  assert (E1 : conn swapped_ = push_c) by (vm_compute; reflexivity). assert (E2 : conn proper_ = push_c) by (vm_compute; reflexivity).
  pose proof (goes_pconf swapped_ _ v r ltac:(vm_compute; reflexivity) E1 (push_conf v r)) as C1. pose proof (goes_pconf proper_ _ v r ltac:(vm_compute; reflexivity) E2 (push_conf v r)) as C2.
  assert (O1 : Own_source swapped_) by (apply ownb_ok; vm_compute; reflexivity). assert (O2 : Own_source proper_) by (apply ownb_ok; vm_compute; reflexivity). assert (F : By_filing proper_) by (apply filedb_ok; vm_compute; reflexivity). assert (G : Founded proper_) by (apply founded_ok; vm_compute; reflexivity).
  split; [exact (push_full _ _ _ _ C1 E1)|]. split; [exact (push_full _ _ _ _ C2 E2)|]. split; [vm_compute; reflexivity|]. pose proof C2 as ((s & R) & Cc).
  destruct (erased _ _ R) as (Re & Ec & _ & Te). { intros q T. destruct (told_promised _ _ _ _ _ _ Cc T) as (i & P). exact (proj1 (promise_own _ _ _ _ _ _ _ Cc P)). }
  assert (Ce : PConf21 v r lims tops (erase proper_)) by (split; [exists s; now apply prun_wide|rewrite Ec; exact Cc]).
  split; [now exists s|]. split; [|split].
  - assert (S : Safe23 (erase proper_)).
    { refine (idle_safe _ _ _ _ _ Ce _ false (erase proper_) [] (eq_sym (app_nil_r _))). intros p n T. apply Te in T as [T N]. apply N. assert (n = 2) as ->. { destruct (Nat.eq_dec n 2) as [|X]; [assumption|exfalso]. unfold Takes in T. unfold proper_, put_ in T. apply in_app_or in T as [T|T].
        - assert (Q : existsb (fun e => match e with RTake _ _ => true | _ => false end) (weave in_time lanes [] push_c) = false) by (vm_compute; reflexivity). rewrite (proj2 (existsb_exists _ _)) in Q; [discriminate Q|]. eexists. split; [exact T|reflexivity].
        - unfold use in T. apply in_map_iff in T as (p' & [= _ <-] & _). now apply X. }
      rewrite E2. exact (proj1 (proj2 (proj2 (proj2 (proj2 (full_there o v r)))))). }
    apply (distinct_same _ _ Re); [rewrite Ec; exact (conf_distinct _ _ _ _ _ Cc)|exact S].
  - refine (push_cross _ _ _ _ false _ 43 2 0 1 C1 O1 _ _ _); [apply takes_ok; vm_compute; reflexivity|apply (owner_ok 43 0 1 swapped_ []); vm_compute; reflexivity|discriminate].
  - exact (push_safe _ _ _ _ _ C2 F O2 G false proper_ [] (eq_sym (app_nil_r _))).
Qed.

(** ** A connection that does not conform *)
(** The server makes a response for stream 1, promises stream 1, which is
    the client's to open, and only then is given the request there. *)
Definition head1 : meaning := Some (1, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Headers true) [])).
Definition clash_ : list rev2 := [RMake (Some 1); ROf (ISay Server [o 1] (Some (1, Promise_ 1 []))); ROf (IWrite Server 1); ROf (IArrive Server 1); ROf (IRead Client [o 1] (Some (1, Promise_ 1 [])) true);
  ROf (ISay Client [o 2] head1); ROf (IWrite Client 25); ROf (IArrive Client 25); ROf (IRead Server [o 2] head1 true);
  RSay 0 (ISay Server [o 3] head1); ROf (IWrite Server 1); ROf (IArrive Server 1); ROf (IRead Client [o 3] head1 true); RTake 1 1].
Theorem clash_there : (exists s, RRun clash_ s) /\ (forall who, Consistent who (conn clash_)) /\ ~ Distinct (conn clash_) /\ Clash clash_ /\ Viol22 clash_ /\ ~ Viol23 clash_.
Proof.
  destruct (ogo_run clash_ [] ist0 RR_here ltac:(vm_compute; reflexivity)) as (s & R). cbn [app] in R. split; [now exists s|].
  assert (Co : forall who, Consistent who (conn clash_)) by (intros []; vm_compute; reflexivity). split; [exact Co|].
  assert (P : promise_at (conn clash_) 0 1 1 1) by (vm_compute; now left). assert (B1 : Begun2 1 (conn clash_)) by (apply begunb_is; vm_compute; reflexivity).
  assert (G : Given (conn clash_) 1) by (exists 1, 0, 1; exact P). split; [intros [D _]; exact (D 1 G B1)|].
  assert (T : Takes clash_ 1 1) by (apply takes_ok; vm_compute; reflexivity). assert (S : Spoken clash_ 1 0 1) by (apply (owner_ok 1 0 1 clash_ []); vm_compute; reflexivity).
  assert (M : Made clash_ 0 (Some 1) []) by (exists (tl clash_); split; reflexivity). assert (Rt : PRight false clash_ 1 0 1) by (exists []; split; [exact M|right; exists 1, 0, 1; split; [exact P|lia]]).
  assert (Cl : Clash clash_).
  { exists 1, 1, 0, []. split; [exact T|]. split; [now exists 1|]. split; [exact M|]. split; [intros (m & [])|]. split; [exact B1|]. split; [exact G|]. exact (proj1 (at_sending _ _ _ _ _ (prun_wide _ _ R) (ex_intro _ 1 S)) Rt). }
  split; [exact Cl|]. split; [apply (old_split _ _ R); now right|]. intros V. apply (push_sound false _ _ (prun_wide _ _ R) Co) in V as (p & n & k & T' & O & N).
  unfold Takes, clash_ in T'. cbn [In] in T'. repeat (destruct T' as [T'|T']; [try discriminate T'|]); [injection T' as <- <-|destruct T']. rewrite (octet_one _ _ _ _ O (ex_intro _ 1 S)) in N. exact (N Rt).
Qed.
