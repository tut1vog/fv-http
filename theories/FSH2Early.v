(** * FS-IV, FS66 to FS68 for HTTP/2: answers that do not depend on what
      has not come, with several streams

    RFC 9113 §8.1: a server "can send a complete response prior to the
    client sending an entire request if the response does not depend on any
    portion of the request that has not been sent and received".

    One order of octets carries all the streams, so what has come is the
    same cut for all of them, wherever it falls, within a frame too.  The
    scene: two POSTs, on streams 1 and 3; both header sections have been
    read, and of the content of the first a frame header and one octet have
    come.

    - [early_streams]: four such executions, by what is still to come on
      each of the two streams.  The server has seen the same, answers both
      requests, the later one first, and all four conform at every level,
      under every reading and with the rules on messages.  An independent
      server answers in all or in none;
    - [same_streams]: whatever is to come, and on however many streams, an
      independent server does the same;
    - [peeks2_dependent]: a server that answers on stream 3 only where the
      content still to come on that stream is the one and not the other;
      [no_trace_property2];
    - [cross_stream]: the content of stream 1 has come and no act has read
      it.  A server may go by it in its answer on stream 3, and is
      independent.  So to be independent is neither to go by what was read
      alone, nor to keep the streams apart.  That an answer is right for
      its own request is another duty ([FSH2Msg.Answers], and the source of
      it [TRMade2.Own_source]).

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into HFXH2Ex FSWindow FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp FSH2Entry FSH2Seen.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack HFH2Examples.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation base := HFH2Fields.base.

(** ** Two requests, and what is still to come *)
Definition one_d (x : bool) : bytes := if x then B "abc" else B "axy".
Definition three_d (y : bool) : bytes := if y then B "de" else B "zw".
Definition heads2 : list act := hello ++ pass_ Client 0 (head_ 1 4 (post_ ++ auth (B "a"))) ++ pass_ Client 0 (head_ 3 4 (post_ ++ auth (B "a"))).
Definition put_ w txt : list act := [Say w txt; Put w (len txt)].
Definition many_a (x y : bool) (n : nat) : list act := heads2 ++ put_ Client (data_ 1 1 (one_d x)) ++ put_ Client (data_ 3 1 (three_d y)) ++ [Come Client n].
Definition many_ (x y : bool) : list iev := run_ (many_a x y 10).
(** The same with the whole of the first content come. *)
Definition come_ (x : bool) : list iev := run_ (many_a x true 12).
Definition ok3_ : bytes := head_ 3 5 ok_.
Definition ok1_ : bytes := head_ 1 5 ok_.
Definition answer2_ : list act := put_ Server ok3_ ++ put_ Server ok1_.
Definition st200 : meaning -> bool := fun x => match x with Some _ => true | None => false end.
Definition says3 : iev := ISay Server ok3_ (Some (3, Msg (HFH2Frames.Fields (HFH2Frames.Headers true) (status_ (B "200"))))).
Definition says1 : iev := ISay Server ok1_ (Some (1, Msg (HFH2Frames.Fields (HFH2Frames.Headers true) (status_ (B "200"))))).
Definition answers2 : list iev := [says3; IWrite Server (len ok3_); says1; IWrite Server (len ok1_)].
Lemma many_split x y : run_ (many_a x y 10 ++ answer2_) = many_ x y ++ answers2. Proof. destruct x, y; vm_compute; reflexivity. Qed.
Lemma come_split x : run_ (many_a x true 12 ++ answer2_) = come_ x ++ answers2. Proof. destruct x; vm_compute; reflexivity. Qed.
Lemma many_conf x y v r : Conf v r lims tops (many_ x y ++ answers2).
Proof. rewrite <- many_split. apply conf_there; [destruct x, y; vm_compute; reflexivity|]. intros who. destruct x, y, who, (v _), (r _); vm_compute; reflexivity. Qed.
Lemma come_conf x v r : Conf v r lims tops (come_ x ++ answers2).
Proof. rewrite <- come_split. apply conf_there; [destruct x; vm_compute; reflexivity|]. intros who. destruct x, who, (v _), (r _); vm_compute; reflexivity. Qed.

(** *** Their messages *)
Import HFH2Fields HFH2Message HFH2Frames.
Definition post_by : list field := [(B ":method", B "POST"); (B ":path", B "/"); (B ":scheme", B "http"); (B ":authority", B "a")].
Lemma post_valid : valid base (Request (B "POST")) post_by.
Proof.
  HFH2Examples.valid_section post_by (@nil field).
  split; [reflexivity|]; left; split; [discriminate|]; split; [apply matchb_spec; reflexivity|]; exists (B "http"),(B "/"); split; [reflexivity|]; split; [reflexivity|]; split; [apply matchb_spec; reflexivity|];
    left; split; [left; reflexivity|]; split; [left; apply matchb_spec; reflexivity|]; constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
Lemma post_request d : request base (B "POST") post_by [Head false post_by; Chunk true d].
Proof. split; [exact post_valid|]. exists false, [Chunk true d]. split; [reflexivity|]. split; [apply LastData|]. intros n [N _]. exfalso. apply N. reflexivity. Qed.
Lemma ok_post : response base (B "POST") 200 (status_ (B "200")) [Head true (status_ (B "200"))].
Proof.
  split.
  - HFH2Examples.valid_section (status_ (B "200")) (@nil field). exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [lia|]. split; [reflexivity|]. exists [], true, []. split; [reflexivity|]. split; [constructor|]. split; [reflexivity|]. split; [unfold trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.
Lemma many_asks x y : Asks base (many_ x y ++ answers2).
Proof.
  intros i. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
  - replace (said_on Client 1 (many_ x y ++ answers2)) with [Head false post_by; Chunk true (one_d x)] by (destruct x, y; vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "POST"); exact post_valid|]. intros _ _. eexists _, _. apply post_request.
  - replace (said_on Client 3 (many_ x y ++ answers2)) with [Head false post_by; Chunk true (three_d y)] by (destruct x, y; vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "POST"); exact post_valid|]. intros _ _. eexists _, _. apply post_request.
  - rewrite (said_quiet [1; 3] Client i); [split; discriminate|destruct x, y; vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
Qed.
Lemma many_answers x y : Answers base (many_ x y ++ answers2).
Proof.
  intros i m. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
  - replace (said_on Server 1 (many_ x y ++ answers2)) with [Head true (status_ (B "200"))] by (destruct x, y; vm_compute; reflexivity). replace (heard_on Server 1 (many_ x y ++ answers2)) with [Head false post_by] by (destruct x, y; vm_compute; reflexivity).
    intros _ M _. replace m with (B "POST") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. exact ok_post.
  - replace (said_on Server 3 (many_ x y ++ answers2)) with [Head true (status_ (B "200"))] by (destruct x, y; vm_compute; reflexivity). replace (heard_on Server 3 (many_ x y ++ answers2)) with [Head false post_by] by (destruct x, y; vm_compute; reflexivity).
    intros _ M _. replace m with (B "POST") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. exact ok_post.
  - rewrite (said_quiet [1; 3] Server i); [intros X; discriminate X|destruct x, y; vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
Qed.

(** ** What is still to come makes no difference *)
Local Abbreviation V := view2.
Local Abbreviation VL := view2_lawful.
(** The client may have said and written anything more, on any stream, and
    its octets may have been cut anywhere. *)
Theorem same_streams B : Serving V B -> Independent V B -> forall h1 h2 es, B h1 -> B h2 -> seen2 h1 = seen2 h2 -> forallb act2 es = true -> (B (h1 ++ es) <-> B (h2 ++ es)).
Proof.
  intros Sv I h1 h2 es H1 H2 E. induction es as [|e es IH] using rev_ind; intros A; [now rewrite !app_nil_r|]. rewrite forallb_app in A. apply andb_true_iff in A as [A1 A2]. cbn in A2. rewrite andb_true_r in A2. specialize (IH A1).
  assert (G : forall a b, B a -> B b -> seen2 a = seen2 b -> (B (a ++ es) -> B (b ++ es)) -> B (a ++ es ++ [e]) -> B (b ++ es ++ [e])).
  { intros a b Ha Hb Eab Q H. rewrite app_assoc in *. pose proof (sv_front _ _ Sv _ _ H) as Hae. pose proof (Q Hae) as Hbe. refine (proj1 (act_open2 B Sv I (a ++ es) (b ++ es) e Hae Hbe _ A2) H).
    pose proof (seen_acts V VL es a (sv_runs _ _ Sv _ Hae) A1) as S1. pose proof (seen_acts V VL es b (sv_runs _ _ Sv _ Hbe) A1) as S2. cbn [V view2 v_seen] in S1, S2. rewrite S1, S2, Eab. reflexivity. }
  split; apply G; auto; tauto.
Qed.
Theorem early_streams : (forall x y v r, Conf v r lims tops (many_ x y ++ answers2)) /\ (forall x y, Asks base (many_ x y ++ answers2) /\ Answers base (many_ x y ++ answers2)) /\
  (forall x y x' y', seen2 (many_ x y) = seen2 (many_ x' y')) /\
  said_on Client 1 (many_ true true) <> said_on Client 1 (many_ false true) /\ said_on Client 3 (many_ true true) <> said_on Client 3 (many_ true false) /\
  (forall x y i, body (heard_on Server i (many_ x y ++ answers2)) = []) /\
  (exists b, came2 (seen2 (many_ true true)) = b ++ firstn 10 (data_ 1 1 (one_d true))) /\
  forall B, Serving V B -> Independent V B -> forall x y x' y', B (many_ x y) -> B (many_ x' y') -> (B (many_ x y ++ answers2) <-> B (many_ x' y' ++ answers2)).
Proof.
  assert (S : forall x y x' y', seen2 (many_ x y) = seen2 (many_ x' y')) by (intros x y x' y'; transitivity (seen2 (many_ true true)); [destruct x, y|destruct x', y']; vm_compute; reflexivity).
  split; [intros; apply many_conf|]. split; [intros x y; split; [apply many_asks|apply many_answers]|]. split; [exact S|]. split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|]. split; [|split].
  - intros x y i. destruct (Nat.eq_dec i 1) as [->|N1]; [destruct x, y; vm_compute; reflexivity|]. destruct (Nat.eq_dec i 3) as [->|N3]; [destruct x, y; vm_compute; reflexivity|].
    unfold heard_on. rewrite (else_quiet [1; 3]); [reflexivity|destruct x, y; vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
  - exists (let b := came2 (seen2 (many_ true true)) in firstn (len b - 10) b). vm_compute. reflexivity.
  - intros B Sv I x y x' y' H1 H2. apply (same_streams B Sv I); auto.
Qed.

(** ** A server that looks, and one that does not *)
Definition on_three (e : iev) : bool := match e with ISay Server _ (Some (3, _)) => true | _ => false end.
Definition will_say (i : nat) (d : bytes) (t : list iev) : bool := bytes_eqb (body (said_on Client i t)) d.
Lemma three_acts : forall e, on_three e = true -> act2 e = true. Proof. intros [[] ? ?|[] ?|[] ?|[] ? ? ?|[] ?|[]|[] ?|[]]; try discriminate; reflexivity. Qed.
Lemma many_runs x y : runs2 (many_ x y ++ [says3]).
Proof. destruct (many_conf x y (fun _ => LMust) (fun _ => Cau)) as ((s & R) & _). change answers2 with ([says3] ++ tl answers2) in R. rewrite app_assoc in R. exact (irun_prefix _ _ _ R). Qed.
Lemma come_runs x : runs2 (come_ x ++ [says3]).
Proof. destruct (come_conf x (fun _ => LMust) (fun _ => Cau)) as ((s & R) & _). change answers2 with ([says3] ++ tl answers2) in R. rewrite app_assoc in R. exact (irun_prefix _ _ _ R). Qed.
Theorem peeks2_dependent : let B := looks V on_three (will_say 3 (B "de")) in Serving V B /\ B (many_ true true) /\ B (many_ true false) /\ B (many_ true true ++ [says3]) /\ ~ B (many_ true false ++ [says3]) /\ ~ Independent V B.
Proof. apply (looks_dependent V VL); first [exact three_acts|apply many_runs|vm_compute; reflexivity]. Qed.
Corollary no_trace_property2 : ~ exists P : list iev -> Prop, forall B, Serving V B -> (Independent V B <-> forall h, B h -> P h).
Proof. destruct peeks2_dependent as (S & _ & _ & _ & _ & N). exact (no_trace_property V VL _ S N). Qed.
Theorem cross_stream : (forall x i, body (heard_on Server i (come_ x)) = []) /\ said_on Client 3 (come_ true) = said_on Client 3 (come_ false) /\
  (forall x, exists b, came2 (seen2 (come_ x)) = b ++ data_ 1 1 (one_d x)) /\
  exists B, Serving V B /\ Independent V B /\ B (come_ true) /\ B (come_ false) /\ B (come_ true ++ [says3]) /\ ~ B (come_ false ++ [says3]) /\ ~ Read_only V B.
Proof.
  split; [|split; [vm_compute; reflexivity|split]].
  - intros x i. destruct (Nat.eq_dec i 1) as [->|N1]; [destruct x; vm_compute; reflexivity|]. destruct (Nat.eq_dec i 3) as [->|N3]; [destruct x; vm_compute; reflexivity|].
    unfold heard_on. rewrite (else_quiet [1; 3]); [reflexivity|destruct x; vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
  - intros x. exists (let b := came2 (seen2 (come_ x)) in firstn (len b - 12) b). destruct x; vm_compute; reflexivity.
  - apply (arrived_counts V VL); [exact (come_runs true)|exact (come_runs false)|reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
Qed.

(** ** And so for the servers that always conform *)
(** Each of these connections is one of a server that is independent, never
    has a choice, and conforms with its messages in all that it does. *)
Theorem early_served v r x y : exists B, KeptM base (v Server) (r Server) lim HFXH2Ex.top B /\ One_way V B /\ B (many_ x y ++ answers2).
Proof.
  destruct (many_conf x y v r) as (R & E). refine (served V VL _ _ (own_stable (MessageEnd base (v Server) (r Server) lim HFXH2Ex.top)) R _).
  apply (own_always (MessageEnd base (v Server) (r Server) lim HFXH2Ex.top) (message_front _ _ _ _ _) _ R). split; [exact (E Server)|]. apply answers_own. apply many_answers.
Qed.
