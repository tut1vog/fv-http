(** * SK-Q7-T69, T70: requests, a push that is used and a push that is
      refused, on one connection, computed

    [mixed_c]: the client GETs on stream 1.  The server promises streams 2
    and 4.  It begins to answer on stream 4, and the client resets that
    stream.  The server answers on stream 1 and on stream 2.  Every frame
    is octets, and both ends conform at every level and under every reading
    ([mixed_conf]).

    - [mixed_served]: the three responses are made once the request on
      stream 1 has been read and before either promise is said.  The
      content of stream 1 is used, and that of stream 2 for the promised
      request.  It is an execution of a server that is independent, always
      conforms, always does what [SKH2PushServe.Serves] asks in the later
      reading, and has no choice left; no prefix has a desync.  In the
      earlier reading it is a desync;
    - [late_ask]: the same octets and the same uses, but the response on
      stream 1 is made before the request there: a desync.  So for the
      client's own requests the time still counts;
    - [misfiled]: and again, with the pushed response made for the request
      on stream 1, on which its promise was said: a desync.  So what the
      response is made for still counts.

    The desync is that of the candidate facts ([SKH2PushDuty.PFacts]), and
    not one of SD 2.2.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Spec HFUri HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Use SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe.
From FvHttp Require HFH2State SKH2Bind.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).

(** ** The checks *)
Definition makesb_at (c : list iev) (j : nat) : bool := match HFH2State.owner j with Client => match had2 c j with [] => false | _ => true end | Server => true end.
Fixpoint makesb (c : list iev) (t : list rev2) : bool := match t with [] => true
  | RMake (Some j) :: r => makesb_at c j && makesb c r | e :: r => makesb (c ++ wire1 e) r end.
Lemma makesb_ok t : makesb [] t = true -> Makes_ok false t.
Proof.
  enough (G : forall t t0, makesb (conn t0) t = true -> forall t1 j t2, t = t1 ++ RMake (Some j) :: t2 -> timely false (conn (t0 ++ t1)) j) by (intros H t0 j t3 E; exact (G t [] H t0 j t3 E)).
  clear t. induction t as [|e t IH]; intros t0 G t1 j t2 E; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as -> E.
  - cbn [makesb] in G. apply andb_true_iff in G as [G _]. rewrite app_nil_r. unfold timely, makesb_at in *. destruct (HFH2State.owner j); [destruct (had2 (conn t0) j); discriminate|discriminate].
  - replace (t0 ++ e1 :: t1) with ((t0 ++ [e1]) ++ t1) by (now rewrite <- app_assoc). refine (IH (t0 ++ [e1]) _ t1 j t2 E). rewrite conn_app. cbn [conn flat_map]. rewrite app_nil_r.
    destruct e1 as [[i|]|k e|e|p n]; cbn [makesb] in G; cbn [wire1] in *; rewrite ?app_nil_r in *; [exact (proj2 (proj1 (andb_true_iff _ _) G))|exact G|exact G|exact G|exact G].
Qed.
(** The response that octet [p] is of, and what it was made for. *)
Definition made_at (t : list rev2) (p : nat) : option (option nat * list iev) := match TRMade2Ex.owner p 0 t with Some (k, _) => cause [] k t | None => None end.
Lemma made_at_ok t p src c : made_at t p = Some (src, c) -> exists k t0, Octet t p k /\ Made t k src t0 /\ conn t0 = c.
Proof.
  unfold made_at. destruct (TRMade2Ex.owner p 0 t) as [[k i]|] eqn:O; [|discriminate]. intros C. apply (owner_ok p k i t []) in O. apply (cause_ok src c t [] k) in C as (t1 & K & E). cbn [app makes flat_map List.length Nat.add] in K, E. exists k, t1. split; [now exists i|]. auto.
Qed.

(** ** The connection *)
Definition mixed_moves := hello_ ++ asks_1 ++ passes Server (promise_ 1 4 (HFXH2Ex.get_ ++ auth (B "a"))) ++
  passes Server (HFXH2Ex.head_ 4 4 HFXH2Ex.ok_) ++ passes Client (reset_ 4 8) ++
  passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 1 1 (B "page")) ++
  passes Server (HFXH2Ex.head_ 2 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 2 1 (B "css")).
Definition mixed_c : list iev := Eval vm_compute in trace_ mixed_moves.
Lemma mixed_is : mixed_c = trace_ mixed_moves. Proof. vm_compute. reflexivity. Qed.
Theorem mixed_conf v r : PConf v r lims tops mixed_c.
Proof. rewrite mixed_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
(** The server's octets from 62 on are on stream 4, those from 72 on on
    stream 1, and those from 95 on on stream 2.  The request on stream 1
    is said at event 16 and read at 19; the promises are 20 and 24. *)
Definition lane3 (a : nat) : nat := if a <? 72 then 2 else if a <? 95 then 0 else 1.
Definition mix_ mk := weave mk lane3 [] mixed_c ++ use 72 95 1 ++ use 95 117 2.
Definition mixed_ := mix_ (fun n => if n =? 20 then [Some 1; Some 2; Some 4] else []).
Definition late_ask_ := mix_ (fun n => if n =? 16 then [Some 1] else if n =? 20 then [Some 2; Some 4] else []).
Definition misfiled_ := mix_ (fun n => if n =? 20 then [Some 1; Some 1; Some 4] else []).

Theorem mixed_served v r : PConf21 v r lims tops mixed_ /\ conn mixed_ = mixed_c /\ By_filing mixed_ /\ Serves false mixed_ /\
  (Promised 2 mixed_c /\ Promised 4 mixed_c /\ exists txt, In (ISay Client txt (Some (4, Rst))) mixed_c) /\
  (Takes mixed_ 72 1 /\ Takes mixed_ 95 2 /\ forall p, ~ Takes mixed_ p 4) /\
  (exists B, RKept false v r lims tops B /\ One_way viewr B /\ B mixed_) /\ (forall x y, mixed_ = x ++ y -> PSafe false x) /\ PDesync true mixed_.
Proof.
  assert (E : conn mixed_ = mixed_c) by (vm_compute; reflexivity). pose proof (goes_pconf mixed_ _ v r ltac:(vm_compute; reflexivity) E (mixed_conf v r)) as C.
  assert (F : By_filing mixed_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source mixed_) by (apply ownb_ok; vm_compute; reflexivity). assert (M : Makes_ok false mixed_) by (apply makesb_ok; vm_compute; reflexivity).
  assert (S : Serves false mixed_) by (split; [exact M|]; pose proof C as ((s & R) & _); exact (proj1 (sends_own _ _ R) O)). assert (T : Takes mixed_ 95 2) by (apply takes_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [exact E|]. split; [exact F|]. split; [exact S|]. split; [split; [apply promisedb_is; vm_compute; reflexivity|split; [apply promisedb_is; vm_compute; reflexivity|]]|split; [split; [apply takes_ok; vm_compute; reflexivity|split; [exact T|intros p; apply idle_ok; vm_compute; reflexivity]]|]].
  - assert (H : existsb (fun e => match e with ISay Client _ (Some (4, Rst)) => true | _ => false end) mixed_c = true) by (vm_compute; reflexivity). apply existsb_exists in H as (e & I & H).
    destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try discriminate H. destruct w; [|discriminate H]. destruct x as [[[|[|[|[|[|i]]]]] [e| |g]]|]; try discriminate H. now exists tx.
  - split; [exact (rserved _ _ _ _ _ _ C S)|]. split; [exact (serves_safe _ _ _ _ false _ C F S false ltac:(discriminate))|]. apply (push_exactly _ _ _ _ true _ C F O). apply (rushed_ok _ 95 2); [exact T|vm_compute; reflexivity].
Qed.
(** The client's own request: the response is made too early. *)
Theorem late_ask v r : PConf21 v r lims tops late_ask_ /\ conn late_ask_ = mixed_c /\ By_filing late_ask_ /\ Sends_own late_ask_ /\ ~ Makes_ok false late_ask_ /\ Takes late_ask_ 72 1 /\ PDesync false late_ask_.
Proof.
  assert (E : conn late_ask_ = mixed_c) by (vm_compute; reflexivity). pose proof (goes_pconf late_ask_ _ v r ltac:(vm_compute; reflexivity) E (mixed_conf v r)) as C.
  assert (F : By_filing late_ask_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source late_ask_) by (apply ownb_ok; vm_compute; reflexivity). assert (S : Sends_own late_ask_) by (pose proof C as ((s & R) & _); exact (proj1 (sends_own _ _ R) O)).
  assert (T : Takes late_ask_ 72 1) by (apply takes_ok; vm_compute; reflexivity). assert (D : PDesync false late_ask_).
  { apply (timing_exactly _ _ _ _ _ C F S). destruct (made_at late_ask_ 72) as [[src c]|] eqn:K; [|vm_compute in K; discriminate K]. pose proof K as K'. apply made_at_ok in K as (k & t0 & Ok & M & Ec). exists 72, 1, k, t0. split; [exact T|]. split; [exact Ok|]. assert (Q : src = Some 1 /\ begunb 1 c = false) by (vm_compute in K'; injection K' as <- <-; split; vm_compute; reflexivity).
    destruct Q as [-> Q]. split; [exact M|]. split; [reflexivity|]. rewrite Ec. intros B. apply begunb_is in B. congruence. }
  split; [exact C|]. split; [exact E|]. split; [exact F|]. split; [exact S|]. split; [|split; [exact T|exact D]]. intros M. exact (proj1 (serves_safe _ _ _ _ false _ C F (conj M S) false ltac:(discriminate) late_ask_ [] (eq_sym (app_nil_r _))) D).
Qed.
(** The pushed response, made for the request that its promise went with. *)
Theorem misfiled v r : PConf21 v r lims tops misfiled_ /\ conn misfiled_ = mixed_c /\ By_filing misfiled_ /\ Makes_ok false misfiled_ /\ ~ Sends_own misfiled_ /\ Takes misfiled_ 95 2 /\ PDesync false misfiled_.
Proof.
  assert (E : conn misfiled_ = mixed_c) by (vm_compute; reflexivity). pose proof (goes_pconf misfiled_ _ v r ltac:(vm_compute; reflexivity) E (mixed_conf v r)) as C.
  assert (F : By_filing misfiled_) by (apply filedb_ok; vm_compute; reflexivity). assert (M : Makes_ok false misfiled_) by (apply makesb_ok; vm_compute; reflexivity).
  assert (T : Takes misfiled_ 95 2) by (apply takes_ok; vm_compute; reflexivity). assert (D : PDesync false misfiled_).
  { apply (mixed_exactly _ _ _ _ _ C F). exists 95, 2. split; [exact T|]. intros U. destruct (made_at misfiled_ 95) as [[src c]|] eqn:K; [|vm_compute in K; discriminate K]. pose proof K as K'. apply made_at_ok in K as (k & t0 & Ok & Md & _). destruct (U _ _ _ Ok Md) as [Q _]. vm_compute in K'. injection K' as <- _. discriminate Q. }
  split; [exact C|]. split; [exact E|]. split; [exact F|]. split; [exact M|]. split; [|split; [exact T|exact D]]. intros S. exact (proj1 (serves_safe _ _ _ _ false _ C F (conj M S) false ltac:(discriminate) misfiled_ [] (eq_sym (app_nil_r _))) D).
Qed.
