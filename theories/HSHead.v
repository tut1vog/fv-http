(** * HS-IV-C3-A: the normative request lifecycle and its observation (HS131-HS140)

    HS-IV-C2-R left three things on the table: the head stage marker was an
    abstract flag with no parsing content (HS-O17b, HS-O17c), the commit
    guard had no established correspondence with RFC 9112 9.3 (HS-O18), and
    the H1 observation's anchor convention had been shown unfaithful once a
    byte can be abandoned.  This round builds the lifecycle on the
    formalisation's own head relation instead of a flag, and records the
    commit starts from the start, so none of the three recurs silently.

    Part A (HS131, HS132) is about bytes only - no execution model:
    [HeadAt] says "these bytes begin with a complete request head, whose
    request line is [rl], and it ends after [h] bytes", defined from
    [Spec.Head], the same relation [Spec.Req] uses.  [head_end] computes it,
    [head_end_sound] and [head_end_complete] tie the two together,
    [head_det] shows the head end and the request line do not depend on
    which lenience the receiver chose, and [rel_rfc_head] shows that the
    protocol relation's own requests have exactly this head. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Dead Ambiguity H1Ser FwdSer ReqFwd ESBytesRFC
  SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto HSRel HSResp HSKeep HSObs.
Import ListNotations.

(** ** HS131: when is a request head complete?

    Not a new definition: [Spec.Head] is the relation [Spec.Req] uses for
    the head of a request, so "the head is complete" is read off the same
    formalisation that defines what a request is. *)
Definition HeadFull (x : bytes) (rl : reqline) (fs : list field) (h : nat) : Prop :=
  exists rest, Head lenient_req x rl fs rest /\ h + length rest = length x.

Definition HeadAt (x : bytes) (rl : reqline) (h : nat) : Prop :=
  exists fs, HeadFull x rl fs h.

(** [head_end] computes it: the request line, the fields as the formal
    parser returns them, and where the head ends. *)
Definition head_end (x : bytes) : option (reqline * list field * nat) :=
  match head_loop lenient_req (S (length x)) x with
  | Ok (rl, fs) rest => Some (rl, fs, length x - length rest)
  | _ => None
  end.

Lemma head_end_sound x rl fs h : head_end x = Some (rl, fs, h) -> HeadFull x rl fs h.
Proof.
  unfold head_end.
  destruct (head_loop lenient_req (S (length x)) x) as [[rl0 fs0] rest| | |] eqn:E;
    try discriminate.
  intros H. injection H as <- <- <-.
  pose proof (head_loop_sound lenient_req _ _ _ _ _ E) as Hh.
  pose proof (Head_length _ _ _ _ _ Hh) as L.
  exists rest. split; [exact Hh|lia].
Qed.

Lemma head_end_some x rl h : HeadAt x rl h -> exists fs, head_end x = Some (rl, fs, h).
Proof.
  intros (fs & rest & Hh & Eh). unfold head_end.
  destruct (head_loop_complete lenient_req _ _ _ _ Hh (S (length x)) ltac:(lia))
    as (fs' & E & _).
  rewrite E. exists fs'. f_equal. f_equal. lia.
Qed.

Lemma head_end_at x rl fs h : head_end x = Some (rl, fs, h) -> HeadAt x rl h.
Proof. intros E. exists fs. exact (head_end_sound x rl fs h E). Qed.

(** ** HS132: the head determines the request line and the head's end

    Two receivers with different lenience settings read the same head from
    the same bytes: same method, same target, same version, and the head
    ends at the same place.  So "the head is complete" and "the method and
    target are determined" are facts about the bytes, not about the
    receiver. *)
Theorem head_det p q x rl1 fs1 r1 rl2 fs2 r2 :
  Head p x rl1 fs1 r1 -> Head q x rl2 fs2 r2 -> rl1 = rl2 /\ r1 = r2.
Proof.
  intros H1 H2.
  apply (Head_mono p lenient (profile_le_lenient p)) in H1.
  apply (Head_mono q lenient (profile_le_lenient q)) in H2.
  destruct (head_loop_complete lenient _ _ _ _ H1 (S (length x)) ltac:(lia)) as (f1 & E1 & _).
  destruct (head_loop_complete lenient _ _ _ _ H2 (S (length x)) ltac:(lia)) as (f2 & E2 & _).
  rewrite E1 in E2. injection E2 as <- <- <-. split; reflexivity.
Qed.

Corollary head_at_unique x rl1 h1 rl2 h2 :
  HeadAt x rl1 h1 -> HeadAt x rl2 h2 -> rl1 = rl2 /\ h1 = h2.
Proof.
  intros (fs1 & r1 & H1 & E1) (fs2 & r2 & H2 & E2).
  destruct (head_det lenient_req lenient_req x rl1 fs1 r1 rl2 fs2 r2 H1 H2) as (-> & Er).
  split; [reflexivity|]. rewrite Er in E1. lia.
Qed.

(** A complete head stays complete, at the same place, when more bytes
    arrive: the receiver never has to take a head stage back. *)
Lemma head_at_app x y rl h : HeadAt x rl h -> HeadAt (x ++ y) rl h.
Proof.
  intros (fs & rest & Hh & Eh). exists fs, (rest ++ y). split.
  - clear Eh. induction Hh as [x x1 rl fs rest Sk E Hh IH|x c x1 rl fs rest E Hr HF].
    + eapply H_skip_empty; [exact Sk|apply pline_app'; exact E|exact IH].
    + eapply H_start; [apply pline_app'; exact E|exact Hr|apply fields_app'; exact HF].
  - rewrite !length_app. lia.
Qed.

Lemma head_at_pos x rl h : HeadAt x rl h -> 0 < h.
Proof.
  intros (fs & rest & Hh & Eh). pose proof (Head_length _ _ _ _ _ Hh). lia.
Qed.

(** Once complete, the head is also what every later read sees: the
    computed head of a longer buffer is the same request line at the same
    place. *)
Corollary head_end_app x y rl fs h :
  head_end x = Some (rl, fs, h) -> exists fs', head_end (x ++ y) = Some (rl, fs', h).
Proof. intros E. apply head_end_some, head_at_app, (head_end_at x rl fs h E). Qed.

(** ** HS132: the head of a request the protocol relation admits

    [Spec.Req] contains [Spec.Head] as its first premise, so a request the
    relation admits has a complete head, and its method and target are that
    head's.  The head also ends no later than the request does. *)
Lemma Chunked_length p x d tr x' : Chunked p x d tr x' -> length x' <= length x.
Proof.
  induction 1 as [x x1 zs ext tr x' E Z X F
                 |x x1 hs ext d x2 data tr x' E Hs Hx Hp Hl Ex _ IH].
  - pose proof (line_length _ _ _ _ _ E).
    pose proof (Fields_length _ _ _ _ _ _ _ F). lia.
  - pose proof (line_length _ _ _ _ _ E). subst x1.
    rewrite length_app in *. cbn [length] in *. lia.
Qed.

Lemma Body_length p minor fs x b tr x' f :
  Body p minor fs x b tr x' f -> length x' <= length x.
Proof.
  intros H.
  destruct H as [x body tr x' _ _ _ _ _ _ _ _ _ HC
                |x n body x' _ _ _ _ _ Ex El|x _ _].
  - exact (Chunked_length _ _ _ _ _ HC).
  - subst x. rewrite length_app. lia.
  - lia.
Qed.

Lemma ReqBody_length p m minor fs x b tr x' f :
  ReqBody p m minor fs x b tr x' f -> length x' <= length x.
Proof.
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT).
  - intros (_ & _ & E & _). subst x'. lia.
  - apply Body_length.
Qed.

Lemma req_head x r rest close :
  Req lenient_req x r rest close ->
  exists h, HeadAt x (req_method r, req_target r, req_version r) h
            /\ h + length rest <= length x.
Proof.
  intros H.
  destruct H as [x m t maj minor fs x1 body tr x' forced close Hh Em Hto Hho Hcn Hb Hcl].
  cbn [req_method req_target req_version].
  pose proof (Head_length _ _ _ _ _ Hh) as Lh.
  pose proof (ReqBody_length _ _ _ _ _ _ _ _ _ Hb) as Lb.
  exists (length x - length x1). split.
  - exists fs, x1. split; [exact Hh|lia].
  - lia.
Qed.

(** The same, read off the protocol relation of HS-IV-B: whenever the
    receiver is allowed to commit [m] from [x] leaving [rest], the bytes
    [x] carry a complete head whose request line names [m]. *)
Theorem rel_rfc_head x m rest :
  RelRfc x m rest -> exists t v h, HeadAt x (m, t, v) h /\ h + length rest <= length x.
Proof.
  intros HR. apply rel_rfc_iff in HR. destruct HR as (t & b & Hbe).
  unfold rel_of_backend, be_spec in Hbe.
  destruct (spec lenient_req x) as [r rest0 close| |] eqn:E; try discriminate.
  injection Hbe as Em Et Eb Er. subst rest0.
  destruct (req_head x r rest close (spec_accept lenient_req x r rest close E))
    as (h & Hh & Lh).
  exists (req_target r), (req_version r), h. rewrite Em in Hh. auto.
Qed.

(** ** HS133-HS136: the normative lifecycle domain

    The state carries what HS-IV-C2 carried, with two changes that answer
    the two findings of HS-IV-C2-R:

    - the head stage is no longer a counter of flags but a list of the
      heads actually parsed, each with its request line, its fields and the
      absolute position where it ends ([n_heads]); a head event can only
      fire when the bytes in the buffer really do carry a complete head;
    - the start of every commit is recorded from the beginning
      ([n_starts]), so the observation never has to rebuild an anchor from
      the previous commit's end.

    There is no "abandon" event here.  That is a property of the domain, not
    a reading of RFC 9112 9.3: this round neither states 9.3 as an
    obligation nor claims that the domain's rules correspond to it.  9.3
    also constrains the client side (read the response content before
    reusing the connection), which is outside this model altogether.  The
    correspondence stays open (HS-O18), and so does whether safety needs it
    (HS-O21).  Nothing below may be read as "the receiver here follows
    9.3". *)
Record nst := NS {
  n_sent : nat; n_deliv : nat; n_read : nat; n_pos : nat;
  n_ends : list nat; n_starts : list nat; n_open : bool;
  n_heads : list (reqline * list field * nat);
  n_prov : list nat; n_cont : list nat; n_fin : nat }.

Definition nbuf (ws : list bytes) (s : nst) : bytes :=
  skipn (n_pos s) (firstn (n_read s) (xs ws)).

(** RFC 9110 10.1.1: the 100-continue expectation. *)
(** The lower-case field name, as [field_values] compares it. *)
Definition s_expect : bytes := [x65; x78; x70; x65; x63; x74].
Definition s_100_continue : bytes :=
  [x31; x30; x30; x2d; x63; x6f; x6e; x74; x69; x6e; x75; x65].
Definition ExpectsContinue (fs : list field) : Prop :=
  exists v, In v (field_values s_expect fs) /\ lower v = s_100_continue.

Inductive NEv :=
| NWrite (n : nat) | NDeliver (n : nat) | NRead (n : nat)
| NHead (rl : reqline) (fs : list field) (h : nat)
| NContinue (i : nat) | NProv (i : nat) | NFinal (i : nat)
| NCommit (m : bytes) | NClose.

Inductive NStep (ws : list bytes) (R : rrel) : nst -> NEv -> nst -> Prop :=
| NS_write s n :
    n_open s = true -> n_sent s + n <= length (xs ws) ->
    NStep ws R s (NWrite n)
      (NS (n_sent s + n) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s) (n_prov s) (n_cont s) (n_fin s))
| NS_deliver s n :
    n_open s = true -> n_deliv s + n <= n_sent s ->
    NStep ws R s (NDeliver n)
      (NS (n_sent s) (n_deliv s + n) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s) (n_prov s) (n_cont s) (n_fin s))
| NS_read s n :
    n_open s = true -> n_read s + n <= n_deliv s ->
    NStep ws R s (NRead n)
      (NS (n_sent s) (n_deliv s) (n_read s + n) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s) (n_prov s) (n_cont s) (n_fin s))
| NS_head s rl fs h :
    n_open s = true -> length (n_heads s) = length (n_ends s) ->
    head_end (nbuf ws s) = Some (rl, fs, h) ->
    NStep ws R s (NHead rl fs h)
      (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s ++ [(rl, fs, n_pos s + h)]) (n_prov s) (n_cont s) (n_fin s))
| NS_continue s i rl fs h :
    n_open s = true -> i = length (n_ends s) ->
    nth_error (n_heads s) i = Some (rl, fs, h) -> ExpectsContinue fs ->
    i = n_fin s ->
    NStep ws R s (NContinue i)
      (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s) (n_prov s) (n_cont s ++ [i]) (n_fin s))
| NS_prov s i :
    n_open s = true -> i = n_fin s -> i < length (n_heads s) ->
    NStep ws R s (NProv i)
      (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s) (n_prov s ++ [i]) (n_cont s) (n_fin s))
| NS_final s i :
    n_open s = true -> i = n_fin s -> i < length (n_heads s) ->
    NStep ws R s (NFinal i)
      (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          true (n_heads s) (n_prov s) (n_cont s) (S (n_fin s)))
| NS_commit s m rest :
    n_open s = true -> length (n_heads s) = S (length (n_ends s)) ->
    R (nbuf ws s) m rest ->
    NStep ws R s (NCommit m)
      (NS (n_sent s) (n_deliv s) (n_read s)
          (n_pos s + (length (nbuf ws s) - length rest))
          (n_ends s ++ [n_pos s + (length (nbuf ws s) - length rest)])
          (n_starts s ++ [n_pos s])
          true (n_heads s) (n_prov s) (n_cont s) (n_fin s))
| NS_close s :
    NStep ws R s NClose
      (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_starts s)
          false (n_heads s) (n_prov s) (n_cont s) (n_fin s)).

Definition NInit (s : nst) : Prop := s = NS 0 0 0 0 [] [] true [] [] [] 0.
Definition NReach (ws : list bytes) (R : rrel) : nst -> Prop :=
  Reach nst NEv NInit (NStep ws R).

Definition NOrd (ws : list bytes) (s : nst) : Prop :=
  n_pos s <= n_read s /\ n_read s <= n_deliv s /\ n_deliv s <= n_sent s /\
  n_sent s <= length (xs ws).

(** HS134: the four things the state distinguishes - a head parsed, an
    interim response, a final response, and a request completed (committed)
    - stand in this order. *)
Definition NStage (s : nst) : Prop :=
  length (n_ends s) <= length (n_heads s) /\
  length (n_heads s) <= length (n_ends s) + 1 /\
  length (n_starts s) = length (n_ends s) /\
  n_fin s <= length (n_heads s) /\
  Forall (fun i => i < length (n_heads s)) (n_prov s) /\
  Forall (fun i => i < length (n_heads s)) (n_cont s) /\
  (0 < length (n_heads s) -> 0 < n_read s).

Lemma n_inv ws R s : NReach ws R s -> NOrd ws s /\ NStage s.
Proof.
  apply (ind_invariant nst NEv NInit (NStep ws R) (fun s => NOrd ws s /\ NStage s)).
  split.
  - intros s' ->. unfold NOrd, NStage. cbn. repeat split; try lia; constructor.
  - intros s0 e s' H Hst. destruct H as ((Hp & Hr & Hd & Hs) & A & A2 & B & C & D & E & F).
    unfold NOrd, NStage in *.
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1];
      cbn [n_sent n_deliv n_read n_pos n_ends n_starts n_heads n_prov n_cont n_fin] in *.
    + repeat split; try lia; assumption.
    + repeat split; try lia; assumption.
    + repeat split; try lia; assumption.
    + pose proof (head_at_pos _ _ _ (head_end_at _ _ _ _ He)) as Lh.
      assert (Lb : 0 < length (nbuf ws s1)).
      { destruct (head_end_at _ _ _ _ He) as (fs0 & rest0 & Hh & Eq).
        pose proof (Head_length _ _ _ _ _ Hh). lia. }
      assert (Lr : n_pos s1 < n_read s1).
      { unfold nbuf in Lb. rewrite length_skipn, length_firstn in Lb. lia. }
      rewrite length_app. cbn [length]. repeat split; try lia.
      * rewrite Forall_forall in D |- *. intros j Hj. specialize (D j Hj). lia.
      * rewrite Forall_forall in E |- *. intros j Hj. specialize (E j Hj). lia.
    + repeat split; try lia.
      * exact D.
      * apply Forall_app. split; [exact E|].
        constructor; [|constructor]. apply nth_error_Some. rewrite Hn. discriminate.
    + repeat split; try lia.
      * apply Forall_app. split; [exact D|]. constructor; [lia|constructor].
      * exact E.
    + repeat split; try lia; assumption.
    + assert (Lb : length (nbuf ws s1) <= n_read s1 - n_pos s1).
      { unfold nbuf. rewrite length_skipn, length_firstn. lia. }
      rewrite !length_app. cbn [length]. repeat split; try lia; assumption.
    + repeat split; try lia; assumption.
Qed.

Corollary n_ord ws R s : NReach ws R s -> NOrd ws s.
Proof. intros H. exact (proj1 (n_inv ws R s H)). Qed.

Corollary n_stage ws R s : NReach ws R s -> NStage s.
Proof. intros H. exact (proj2 (n_inv ws R s H)). Qed.

(** HS133: a response only ever goes to a request whose head has been
    parsed.  With HS132 that means its method and target are determined -
    which is the part of RFC 9110 10.1.1's precondition that HS-IV-C2 could
    not state.  This is a statement about *this* domain's rules; the general
    relation between a response and the arrival of the request it answers
    (HS-O17b) stays open, and so does HS-O17c outside this domain. *)
Lemma nth_error_heads s i :
  i < length (n_heads s) -> exists rl fs h, nth_error (n_heads s) i = Some (rl, fs, h).
Proof.
  intros L. destruct (nth_error (n_heads s) i) as [[[rl fs] h]|] eqn:E.
  - exists rl, fs, h. reflexivity.
  - apply nth_error_None in E. lia.
Qed.

Corollary n_final_head ws R s i :
  NReach ws R s -> i < n_fin s ->
  exists rl fs h, nth_error (n_heads s) i = Some (rl, fs, h).
Proof.
  intros HR Li. destruct (n_stage ws R s HR) as (_ & _ & _ & C & _).
  apply nth_error_heads. lia.
Qed.

Corollary n_prov_head ws R s i :
  NReach ws R s -> In i (n_prov s) ->
  exists rl fs h, nth_error (n_heads s) i = Some (rl, fs, h).
Proof.
  intros HR Hi. destruct (n_stage ws R s HR) as (_ & _ & _ & _ & D & _).
  rewrite Forall_forall in D. apply nth_error_heads, (D i Hi).
Qed.

Corollary n_resp_arrived ws R s :
  NReach ws R s -> 0 < n_fin s \/ n_prov s <> [] \/ n_cont s <> [] -> 0 < n_read s.
Proof.
  intros HR Hs. destruct (n_stage ws R s HR) as (_ & _ & _ & C & D & E & F).
  apply F. destruct Hs as [L|[Hp|Hc]]; [lia| |].
  - destruct (n_prov s) as [|i l]; [congruence|].
    rewrite Forall_forall in D. specialize (D i ltac:(cbn; auto)). lia.
  - destruct (n_cont s) as [|i l]; [congruence|].
    rewrite Forall_forall in E. specialize (E i ltac:(cbn; auto)). lia.
Qed.

(** ** HS137: the observation, with the anchors the execution recorded

    Nothing is rebuilt from a previous commit's end here.  And because this
    domain has no way to consume a byte except by committing it, the
    recorded anchors are the previous ends - so the H1 convention happens
    to be faithful here too, and that is a theorem, not an assumption. *)
Lemma n_pos_last ws R s : NReach ws R s -> n_pos s = prev (n_ends s) (length (n_ends s)).
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1];
      cbn [n_pos n_ends] in *; try exact IH.
    rewrite length_app. cbn [length]. unfold prev.
    rewrite Nat.add_1_r. cbn [Nat.pred].
    rewrite nth_middle. reflexivity.
Qed.

Definition NCont (s : nst) : Prop :=
  forall j, j < length (n_ends s) -> nth j (n_starts s) 0 = ms (n_ends s) j.

Theorem n_contiguous ws R s : NReach ws R s -> NCont s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - rewrite Hi. intros j Lj. cbn in Lj. lia.
  - pose proof (n_pos_last ws R s0 HR) as Ep.
    destruct (n_inv ws R s0 HR) as (_ & _ & _ & Bst & _).
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1];
      cbn [n_ends n_starts n_pos] in *; try exact IH.
    intros j Lj. cbn [n_ends n_starts n_pos] in Lj |- *.
    rewrite length_app in Lj. cbn [length] in Lj.
    destruct (Nat.lt_ge_cases j (length (n_ends s1))) as [Lt|Ge].
    + rewrite app_nth1 by lia. rewrite (IH j Lt).
      unfold ms, prev. destruct j as [|j]; [reflexivity|].
      rewrite app_nth1 by lia. reflexivity.
    + assert (Ej : j = length (n_ends s1)) by lia. subst j.
      rewrite app_nth2 by lia. rewrite Bst, Nat.sub_diag. cbn [nth].
      unfold ms. rewrite Ep. unfold prev.
      destruct (length (n_ends s1)) as [|k] eqn:Ek; [reflexivity|].
      rewrite app_nth1 by lia. reflexivity.
Qed.

(** The request-direction part of the state is exactly HS-IV-B's: the head
    records, the interim responses and the continue records do not touch
    it.  So every execution of this domain is an HS-IV-B execution. *)
Definition nerase (s : nst) : cst :=
  CS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s) (n_open s).

Lemma nbuf_erase ws s : nbuf ws s = cbuf ws (nerase s).
Proof. reflexivity. Qed.

Theorem nreach_erase ws R s : NReach ws R s -> RReach ws R (nerase s).
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit. unfold CInit, nerase. rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1].
    + eapply RNext; [exact IH|]. exact (RS_write ws R (nerase s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_deliver ws R (nerase s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_read ws R (nerase s1) n Ho L).
    + rewrite <- Ho. exact IH.
    + rewrite <- Ho. exact IH.
    + rewrite <- Ho. exact IH.
    + rewrite <- Ho. exact IH.
    + eapply RNext; [exact IH|]. exact (RS_commit ws R (nerase s1) m rest Ho HRc).
    + eapply RNext; [exact IH|]. exact (RS_close ws R (nerase s1)).
Qed.

Definition nfoot (s : nst) : list (rmsg nat) :=
  map (fun j => RM (nth j (n_starts s) 0)
                   (iv (nth j (n_starts s) 0) (nth j (n_ends s) 0)))
      (List.seq 0 (length (n_ends s))).

Definition npi (ws : list bytes) (s : nst) : hop nat :=
  Hop (h1_w (firstn (xfull ws (n_sent s)) (xc ws))) (nfoot s).

(** Here the two readings coincide, and that is proved, not assumed. *)
Lemma npi_cpi ws s : NCont s -> npi ws s = cpi ws (nerase s).
Proof.
  intros C. unfold npi, cpi, zpi, z_of_c, nerase, nfoot, h1_r.
  cbn [z_sent z_ends c_sent c_ends].
  f_equal. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  rewrite (C j ltac:(lia)). reflexivity.
Qed.

Corollary npi_faithful ws R s : NReach ws R s -> npi ws s = cpi ws (nerase s).
Proof. intros HR. exact (npi_cpi ws s (n_contiguous ws R s HR)). Qed.

(** ** HS139: the target theorem, attempted directly on the extended domain *)
Theorem n_boundary ws R s :
  Forall SpecSends ws -> ProtoRel R -> NReach ws R s ->
  HopSI (npi ws s) /\ Exclusive (hr (npi ws s)).
Proof.
  intros Hws HP HR. rewrite (npi_faithful ws R s HR).
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach ws (be_spec lenient_req) (nerase s)).
  { apply rel_in_proto.
    exact (rreach_mono ws R RelRfc HP (nerase s) (nreach_erase ws R s HR)). }
  exact (cpi_boundary ws (be_spec lenient_req) SpecSends spec_sends_frames
           spec_sends_nonempty Hws Hbd Hrs (nerase s) HC).
Qed.

Record nexec := NE {
  ne_n : nat;
  ne_ws : nat -> list bytes;
  ne_R : nat -> rrel;
  ne_st : nat -> nst }.

Definition NormExec (t : nexec) : Prop :=
  forall k, k <= ne_n t ->
    Forall SpecSends (ne_ws t k) /\ ProtoRel (ne_R t k) /\
    NReach (ne_ws t k) (ne_R t k) (ne_st t k).

Definition nobs (t : nexec) : forall k, hop nat :=
  fun k => npi (ne_ws t k) (ne_st t k).

Theorem hs_norm_no : HSNo NormExec ne_n nobs.
Proof.
  apply hs_no_of_boundary. intros t C k Lk. destruct (C k Lk) as (Hws & HP & HR).
  exact (n_boundary (ne_ws t k) (ne_R t k) (ne_st t k) Hws HP HR).
Qed.

Corollary hs_norm_not_yes : ~ HSYes NormExec ne_n nobs.
Proof. apply hs_no_iff. exact hs_norm_no. Qed.

(** ** HS138: every HS-IV-B execution is an execution of this domain

    This is where HS131 pays: a commit the protocol relation admits always
    has a complete head in the buffer ([rel_rfc_head]), so the head event
    can always be inserted before it.  The head stage therefore excludes no
    HS-IV-B behaviour, and the request-direction state is carried over
    unchanged, so the observation is the same one. *)
Theorem rreach_to_nreach ws R s :
  ProtoRel R -> RReach ws R s ->
  exists s', NReach ws R s' /\ nerase s' = s /\
             length (n_heads s') = length (n_ends s').
Proof.
  intros HP HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - exists (NS 0 0 0 0 [] [] true [] [] [] 0). split; [|split].
    + apply RInit. reflexivity.
    + unfold CInit in Hi. rewrite Hi. reflexivity.
    + reflexivity.
  - destruct IH as (n0 & HN & En & Eh).
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho|s1].
    + exists (NS (n_sent n0 + n) (n_deliv n0) (n_read n0) (n_pos n0) (n_ends n0)
                 (n_starts n0) true (n_heads n0) (n_prov n0) (n_cont n0) (n_fin n0)).
      rewrite <- En in Ho, L. split; [|split].
      * eapply RNext; [exact HN|]. exact (NS_write ws R n0 n Ho L).
      * rewrite <- En. reflexivity.
      * exact Eh.
    + exists (NS (n_sent n0) (n_deliv n0 + n) (n_read n0) (n_pos n0) (n_ends n0)
                 (n_starts n0) true (n_heads n0) (n_prov n0) (n_cont n0) (n_fin n0)).
      rewrite <- En in Ho, L. split; [|split].
      * eapply RNext; [exact HN|]. exact (NS_deliver ws R n0 n Ho L).
      * rewrite <- En. reflexivity.
      * exact Eh.
    + exists (NS (n_sent n0) (n_deliv n0) (n_read n0 + n) (n_pos n0) (n_ends n0)
                 (n_starts n0) true (n_heads n0) (n_prov n0) (n_cont n0) (n_fin n0)).
      rewrite <- En in Ho, L. split; [|split].
      * eapply RNext; [exact HN|]. exact (NS_read ws R n0 n Ho L).
      * rewrite <- En. reflexivity.
      * exact Eh.
    + assert (Hb : nbuf ws n0 = cbuf ws s1) by (rewrite <- En; reflexivity).
      assert (HRf : RelRfc (cbuf ws s1) m rest) by (apply HP; exact HRc).
      destruct (rel_rfc_head (cbuf ws s1) m rest HRf) as (tg & vr & h & Hha & Lh).
      destruct (head_end_some (cbuf ws s1) (m, tg, vr) h Hha) as (fs & Hhe).
      rewrite <- En in Ho, HRc.
      assert (HN1 : NReach ws R
                (NS (n_sent n0) (n_deliv n0) (n_read n0) (n_pos n0) (n_ends n0)
                    (n_starts n0) true (n_heads n0 ++ [(m, tg, vr, fs, n_pos n0 + h)])
                    (n_prov n0) (n_cont n0) (n_fin n0))).
      { eapply RNext; [exact HN|].
        exact (NS_head ws R n0 (m, tg, vr) fs h Ho Eh ltac:(rewrite Hb; exact Hhe)). }
      exists (NS (n_sent n0) (n_deliv n0) (n_read n0)
                 (n_pos n0 + (length (nbuf ws n0) - length rest))
                 (n_ends n0 ++ [n_pos n0 + (length (nbuf ws n0) - length rest)])
                 (n_starts n0 ++ [n_pos n0]) true
                 (n_heads n0 ++ [(m, tg, vr, fs, n_pos n0 + h)])
                 (n_prov n0) (n_cont n0) (n_fin n0)).
      split; [|split].
      * eapply RNext; [exact HN1|].
        exact (NS_commit ws R
                 (NS (n_sent n0) (n_deliv n0) (n_read n0) (n_pos n0) (n_ends n0)
                     (n_starts n0) true (n_heads n0 ++ [(m, tg, vr, fs, n_pos n0 + h)])
                     (n_prov n0) (n_cont n0) (n_fin n0)) m rest eq_refl
                 ltac:(cbn [n_heads n_ends]; rewrite length_app; cbn [length]; lia)
                 HRc).
      * rewrite <- En. reflexivity.
      * cbn [n_heads n_ends]. rewrite !length_app. cbn [length]. lia.
    + exists (NS (n_sent n0) (n_deliv n0) (n_read n0) (n_pos n0) (n_ends n0)
                 (n_starts n0) false (n_heads n0) (n_prov n0) (n_cont n0) (n_fin n0)).
      split; [|split].
      * eapply RNext; [exact HN|]. exact (NS_close ws R n0).
      * rewrite <- En. reflexivity.
      * exact Eh.
    + exists (NS (n_sent n0) (n_deliv n0) (n_read n0) (n_pos n0) (n_ends n0)
                 (n_starts n0) false (n_heads n0) (n_prov n0) (n_cont n0) (n_fin n0)).
      split; [|split].
      * eapply RNext; [exact HN|]. exact (NS_close ws R n0).
      * rewrite <- En. reflexivity.
      * exact Eh.
Qed.

Corollary rreach_to_nreach_obs ws R s :
  ProtoRel R -> RReach ws R s ->
  exists s', NReach ws R s' /\ npi ws s' = cpi ws s.
Proof.
  intros HP HR. destruct (rreach_to_nreach ws R s HP HR) as (s' & HN & En & _).
  exists s'. split; [exact HN|]. rewrite (npi_faithful ws R s' HN), En. reflexivity.
Qed.

(** ** HS135: a concrete request that carries the 100-continue expectation

    The Expect branch of [NStep] must not be vacuous: there has to be a
    byte string the formal parser accepts whose parsed field list really
    satisfies [ExpectsContinue].  This is that string - but only as a
    model-internal non-vacuity witness: it has no content, and RFC 9110
    10.1.1 forbids a client from generating a 100-continue expectation in a
    request without content, which [SpecSends] does not yet require
    (HS-O19).  [msg_exp_c] below is the witness that also meets the
    sender-side obligation. *)
Definition l_expect : bytes := [x45; x78; x70; x65; x63; x74] ++ COLON :: s_100_continue.
Definition msg_exp : bytes := SpecHead s_GET_m [x2f] [l_host; l_expect].

Definition s_expect_sent : bytes := [x45; x78; x70; x65; x63; x74].
Definition fs_exp : list field :=
  [(s_Host, [x61]); (s_expect_sent, s_100_continue)].

Lemma msg_exp_sends : SpecSends msg_exp.
Proof.
  exists s_GET_m, [x2f], [l_host; l_expect], fs_exp, [], [], [].
  split; [symmetry; apply app_nil_r|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [repeat (constructor; [apply matchb_spec; vm_compute; reflexivity|]); constructor|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [vm_compute; constructor|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  apply BB_none; vm_compute; reflexivity.
Qed.

Lemma fs_exp_expects : ExpectsContinue fs_exp.
Proof.
  exists s_100_continue. split.
  - vm_compute. left. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** The parsed head of [msg_exp]: a complete head, 47 bytes, no body. *)
Definition hd_exp : reqline * list field * nat := ((s_GET_m, [x2f], (1, 1)), fs_exp, 47).

Lemma head_end_msg_exp : head_end msg_exp = Some hd_exp.
Proof. vm_compute. reflexivity. Qed.

Lemma rel_rfc_msg_exp : RelRfc msg_exp s_GET_m [].
Proof.
  apply (proj2 (rel_rfc_iff msg_exp s_GET_m [])).
  exists [x2f], []. vm_compute. reflexivity.
Qed.

(** ** HS136: normal termination of a persistent connection

    Exactly three things, no more: the connection is closed, every head the
    state has recorded has been committed, and every commit has a final
    response.  It says nothing about bytes in the buffer that no head event
    has claimed, and nothing about whether everything the sender wrote was
    attributed to some request - those two are HS-O25, unproved.  So do not
    read [NormalEnd] as "no half-parsed head": read it as "no recorded
    request left unanswered".  [n_close_terminal] is the other half: once
    closed, no further request work happens.  The model does not require a
    connection to end this way; [NS_close] has no premise. *)
Definition NormalEnd (s : nst) : Prop :=
  n_open s = false /\ length (n_heads s) = length (n_ends s) /\
  n_fin s = length (n_ends s).

Lemma n_close_terminal ws R s e s' :
  NStep ws R s e s' -> n_open s = false ->
  n_ends s' = n_ends s /\ n_heads s' = n_heads s /\ n_fin s' = n_fin s /\
  n_starts s' = n_starts s.
Proof.
  intros Hst Hc. destruct Hst; cbn [n_ends n_heads n_fin n_starts];
    try (rewrite Hc in *; discriminate); repeat split.
Qed.

Lemma normal_end_answered s :
  NormalEnd s -> forall i, i < length (n_heads s) -> i < n_fin s.
Proof. intros (_ & Hh & Hf) i Hi. rewrite Hf, <- Hh. exact Hi. Qed.

(** ** HS140: the domain is not vacuous

    One execution that runs the whole normative lifecycle on a request that
    carries the 100-continue expectation: write, deliver, read, head, a
    100-continue, the commit, the final response, and a normal close. *)
Definition nw_ws : list bytes := [msg_exp].

Definition nw0 : nst := NS 0 0 0 0 [] [] true [] [] [] 0.
Definition nw1 : nst := NS 47 0 0 0 [] [] true [] [] [] 0.
Definition nw2 : nst := NS 47 47 0 0 [] [] true [] [] [] 0.
Definition nw3 : nst := NS 47 47 47 0 [] [] true [] [] [] 0.
Definition nw4 : nst := NS 47 47 47 0 [] [] true [hd_exp] [] [] 0.
Definition nw5 : nst := NS 47 47 47 0 [] [] true [hd_exp] [] [0] 0.
Definition nw6 : nst := NS 47 47 47 47 [47] [0] true [hd_exp] [] [0] 0.
Definition nw7 : nst := NS 47 47 47 47 [47] [0] true [hd_exp] [] [0] 1.
Definition nw8 : nst := NS 47 47 47 47 [47] [0] false [hd_exp] [] [0] 1.

Lemma nw_reach : NReach nw_ws RelRfc nw8.
Proof.
  assert (R0 : NReach nw_ws RelRfc nw0) by (apply RInit; reflexivity).
  assert (R1 : NReach nw_ws RelRfc nw1).
  { eapply RNext; [exact R0|].
    exact (NS_write nw_ws RelRfc nw0 47 eq_refl ltac:(vm_compute; lia)). }
  assert (R2 : NReach nw_ws RelRfc nw2).
  { eapply RNext; [exact R1|].
    exact (NS_deliver nw_ws RelRfc nw1 47 eq_refl ltac:(cbn; lia)). }
  assert (R3 : NReach nw_ws RelRfc nw3).
  { eapply RNext; [exact R2|].
    exact (NS_read nw_ws RelRfc nw2 47 eq_refl ltac:(cbn; lia)). }
  assert (R4 : NReach nw_ws RelRfc nw4).
  { eapply RNext; [exact R3|].
    exact (NS_head nw_ws RelRfc nw3 (s_GET_m, [x2f], (1, 1)) fs_exp 47
             eq_refl eq_refl
             ltac:(replace (nbuf nw_ws nw3) with msg_exp by (vm_compute; reflexivity);
                   exact head_end_msg_exp)). }
  assert (R5 : NReach nw_ws RelRfc nw5).
  { eapply RNext; [exact R4|].
    exact (NS_continue nw_ws RelRfc nw4 0 (s_GET_m, [x2f], (1, 1)) fs_exp 47
             eq_refl eq_refl eq_refl fs_exp_expects eq_refl). }
  assert (R6 : NReach nw_ws RelRfc nw6).
  { eapply RNext; [exact R5|].
    exact (NS_commit nw_ws RelRfc nw5 s_GET_m [] eq_refl eq_refl
             ltac:(replace (nbuf nw_ws nw5) with msg_exp by (vm_compute; reflexivity);
                   exact rel_rfc_msg_exp)). }
  assert (R7 : NReach nw_ws RelRfc nw7).
  { eapply RNext; [exact R6|].
    exact (NS_final nw_ws RelRfc nw6 0 eq_refl eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R7|]. exact (NS_close nw_ws RelRfc nw7).
Qed.

Definition t_norm : nexec := NE 0 (fun _ => nw_ws) (fun _ => RelRfc) (fun _ => nw8).

Theorem hs_norm_nonvacuous :
  NormExec t_norm /\ NormalEnd (ne_st t_norm (ne_n t_norm)) /\
  n_cont (ne_st t_norm (ne_n t_norm)) = [0] /\
  n_fin (ne_st t_norm (ne_n t_norm)) = 1 /\
  length (hr (nobs t_norm (ne_n t_norm))) = 1 /\
  ~ ChainSmuggling (nobs t_norm) (ne_n t_norm).
Proof.
  assert (C : NormExec t_norm).
  { intros k _. cbn [ne_ws ne_R ne_st t_norm].
    split; [repeat constructor; exact msg_exp_sends|].
    split; [intros x m rest H; exact H|exact nw_reach]. }
  split; [exact C|].
  split; [repeat split|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  intros Hcs. exact (hs_norm_no t_norm C Hcs).
Qed.

(** ** HS-F61: a witness that also meets the sender's Expect obligation

    RFC 9110 10.1.1 forbids a client from generating a 100-continue
    expectation in a request that has no content, so [msg_exp] above is a
    model-internal non-vacuity witness only: it exercises the Expect branch
    of [NStep], but a conforming client would not have sent it.  This is a
    request that carries content, so the expectation is the one the standard
    describes. *)
Definition s_POST_m : bytes := [x50; x4f; x53; x54].
Definition b_body5 : bytes := [x68; x65; x6c; x6c; x6f].
Definition l_cl5 : bytes := s_content_length ++ COLON :: [x35].
Definition msg_exp_c : bytes :=
  SpecHead s_POST_m [x2f] [l_host; l_cl5; l_expect] ++ b_body5.
Definition hd_exp_c_head : bytes := SpecHead s_POST_m [x2f] [l_host; l_cl5; l_expect].

Definition fs_exp_c : list field :=
  [(s_Host, [x61]); (s_content_length, [x35]); (s_expect_sent, s_100_continue)].

Lemma cl5_values : field_values s_content_length fs_exp_c = [[x35]].
Proof. vm_compute. reflexivity. Qed.

Lemma cl5_elems : cl_elems (field_values s_content_length fs_exp_c) = [[x35]].
Proof. vm_compute. reflexivity. Qed.

Lemma msg_exp_c_sends : SpecSends msg_exp_c.
Proof.
  exists s_POST_m, [x2f], [l_host; l_cl5; l_expect], fs_exp_c, b_body5, b_body5, [].
  split; [reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [repeat (constructor; [apply matchb_spec; vm_compute; reflexivity|]); constructor|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [rewrite cl5_values; constructor;
          [apply matchb_spec; vm_compute; reflexivity|constructor]|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  apply (BB_length fs_exp_c b_body5 5 b_body5 []).
  - vm_compute; reflexivity.
  - rewrite cl5_elems. discriminate.
  - rewrite cl5_elems. constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
  - rewrite cl5_elems. constructor; [vm_compute; reflexivity|constructor].
  - symmetry; apply app_nil_r.
  - reflexivity.
Qed.

Lemma fs_exp_c_expects : ExpectsContinue fs_exp_c.
Proof.
  exists s_100_continue. split.
  - vm_compute. left. reflexivity.
  - vm_compute. reflexivity.
Qed.

Definition hd_exp_c : reqline * list field * nat := ((s_POST_m, [x2f], (1, 1)), fs_exp_c, 66).

Lemma head_end_msg_exp_c : head_end hd_exp_c_head = Some hd_exp_c.
Proof. vm_compute. reflexivity. Qed.

Lemma rel_rfc_msg_exp_c : RelRfc msg_exp_c s_POST_m [].
Proof.
  apply (proj2 (rel_rfc_iff msg_exp_c s_POST_m [])).
  exists [x2f], b_body5. vm_compute. reflexivity.
Qed.

(** The three stages the review asked to separate: the head is complete at
    [nc4] with 66 of the 71 bytes read, the 100-continue goes out at [nc5]
    before the content has arrived, the content arrives at [nc6], and only
    then is the request committed at [nc7]. *)
Definition nwc_ws : list bytes := [msg_exp_c].

Definition nc0 : nst := NS 0 0 0 0 [] [] true [] [] [] 0.
Definition nc1 : nst := NS 71 0 0 0 [] [] true [] [] [] 0.
Definition nc2 : nst := NS 71 71 0 0 [] [] true [] [] [] 0.
Definition nc3 : nst := NS 71 71 66 0 [] [] true [] [] [] 0.
Definition nc4 : nst := NS 71 71 66 0 [] [] true [hd_exp_c] [] [] 0.
Definition nc5 : nst := NS 71 71 66 0 [] [] true [hd_exp_c] [] [0] 0.
Definition nc6 : nst := NS 71 71 71 0 [] [] true [hd_exp_c] [] [0] 0.
Definition nc7 : nst := NS 71 71 71 71 [71] [0] true [hd_exp_c] [] [0] 0.
Definition nc8 : nst := NS 71 71 71 71 [71] [0] true [hd_exp_c] [] [0] 1.
Definition nc9 : nst := NS 71 71 71 71 [71] [0] false [hd_exp_c] [] [0] 1.

Lemma nc_reach : NReach nwc_ws RelRfc nc9.
Proof.
  assert (R0 : NReach nwc_ws RelRfc nc0) by (apply RInit; reflexivity).
  assert (R1 : NReach nwc_ws RelRfc nc1).
  { eapply RNext; [exact R0|].
    exact (NS_write nwc_ws RelRfc nc0 71 eq_refl ltac:(vm_compute; lia)). }
  assert (R2 : NReach nwc_ws RelRfc nc2).
  { eapply RNext; [exact R1|].
    exact (NS_deliver nwc_ws RelRfc nc1 71 eq_refl ltac:(cbn; lia)). }
  assert (R3 : NReach nwc_ws RelRfc nc3).
  { eapply RNext; [exact R2|].
    exact (NS_read nwc_ws RelRfc nc2 66 eq_refl ltac:(cbn; lia)). }
  assert (R4 : NReach nwc_ws RelRfc nc4).
  { eapply RNext; [exact R3|].
    exact (NS_head nwc_ws RelRfc nc3 (s_POST_m, [x2f], (1, 1)) fs_exp_c 66
             eq_refl eq_refl
             ltac:(replace (nbuf nwc_ws nc3) with hd_exp_c_head
                     by (vm_compute; reflexivity);
                   exact head_end_msg_exp_c)). }
  assert (R5 : NReach nwc_ws RelRfc nc5).
  { eapply RNext; [exact R4|].
    exact (NS_continue nwc_ws RelRfc nc4 0 (s_POST_m, [x2f], (1, 1)) fs_exp_c 66
             eq_refl eq_refl eq_refl fs_exp_c_expects eq_refl). }
  assert (R6 : NReach nwc_ws RelRfc nc6).
  { eapply RNext; [exact R5|].
    exact (NS_read nwc_ws RelRfc nc5 5 eq_refl ltac:(cbn; lia)). }
  assert (R7 : NReach nwc_ws RelRfc nc7).
  { eapply RNext; [exact R6|].
    exact (NS_commit nwc_ws RelRfc nc6 s_POST_m [] eq_refl eq_refl
             ltac:(replace (nbuf nwc_ws nc6) with msg_exp_c
                     by (vm_compute; reflexivity);
                   exact rel_rfc_msg_exp_c)). }
  assert (R8 : NReach nwc_ws RelRfc nc8).
  { eapply RNext; [exact R7|].
    exact (NS_final nwc_ws RelRfc nc7 0 eq_refl eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R8|]. exact (NS_close nwc_ws RelRfc nc8).
Qed.

Definition t_norm_c : nexec := NE 0 (fun _ => nwc_ws) (fun _ => RelRfc) (fun _ => nc9).

Theorem hs_norm_expect_conforming :
  SpecSends msg_exp_c /\ ExpectsContinue fs_exp_c /\
  NormExec t_norm_c /\ NormalEnd nc9 /\
  n_read nc4 = 66 /\ length (xs nwc_ws) = 71 /\ n_ends nc5 = [] /\ n_cont nc5 = [0] /\
  n_read nc6 = 71 /\ n_ends nc7 = [71] /\
  ~ ChainSmuggling (nobs t_norm_c) (ne_n t_norm_c).
Proof.
  assert (C : NormExec t_norm_c).
  { intros k _. cbn [ne_ws ne_R ne_st t_norm_c].
    split; [repeat constructor; exact msg_exp_c_sends|].
    split; [intros x m rest H; exact H|exact nc_reach]. }
  split; [exact msg_exp_c_sends|]. split; [exact fs_exp_c_expects|].
  split; [exact C|]. split; [repeat split|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  intros Hcs. exact (hs_norm_no t_norm_c C Hcs).
Qed.

(** ** HS-F62: one association rule for all three response events

    RFC 9112 9.2 has the client attribute a response to the first request
    that has no final response yet, and 9.3.2 requires responses to go out
    in request-receipt order.  All three response events therefore carry the
    same index, [n_fin s]; interim responses and 100-continue leave it where
    it is, a final response advances it by one.  Internal processing order
    is not modelled at all: the model constrains the wire order only. *)
Definition resp_target (e : NEv) : option nat :=
  match e with
  | NContinue i => Some i | NProv i => Some i | NFinal i => Some i
  | _ => None
  end.

Theorem n_resp_first_unanswered ws R s e s' i :
  NStep ws R s e s' -> resp_target e = Some i ->
  i = n_fin s /\ (forall j, j < i -> j < n_fin s) /\ i < length (n_heads s).
Proof.
  intros Hst Hi. destruct Hst; cbn in Hi; try discriminate.
  - injection Hi as <-. split; [assumption|]. split; [intros j Hj; lia|].
    apply nth_error_Some. intros Hc.
    rewrite Hc in H1. discriminate.
  - injection Hi as <-. split; [assumption|]. split; [intros j Hj; lia|assumption].
  - injection Hi as <-. split; [assumption|]. split; [intros j Hj; lia|assumption].
Qed.

Lemma n_final_advance ws R s i s' :
  NStep ws R s (NFinal i) s' -> i = n_fin s /\ n_fin s' = S (n_fin s).
Proof.
  intros Hst. inversion Hst; subst; repeat split; (reflexivity || assumption).
Qed.

Lemma n_prov_no_advance ws R s i s' :
  NStep ws R s (NProv i) s' -> i = n_fin s /\ n_fin s' = n_fin s.
Proof.
  intros Hst. inversion Hst; subst; repeat split; (reflexivity || assumption).
Qed.

Lemma n_continue_no_advance ws R s i s' :
  NStep ws R s (NContinue i) s' ->
  i = n_fin s /\ i = length (n_ends s) /\ n_fin s' = n_fin s.
Proof.
  intros Hst. inversion Hst; subst; repeat split; (reflexivity || assumption).
Qed.

(** ** HS-F65: where a recorded head comes from

    [n_resp_arrived] on its own only says that bytes have been read; it does
    not say the recorded head is a real head.  This does: entry j of
    [n_heads] starts at the position the state records for request j - the
    commit start for a request already committed, the current read position
    for the one in flight - and the parser reads a complete head there. *)
Definition NHeadsSound (ws : list bytes) (s : nst) : Prop :=
  forall j rl fs h, nth_error (n_heads s) j = Some (rl, fs, h) ->
    HeadAt (skipn (nth j (n_starts s ++ [n_pos s]) 0) (xs ws)) rl
           (h - nth j (n_starts s ++ [n_pos s]) 0) /\
    nth j (n_starts s ++ [n_pos s]) 0 < h.

Theorem n_heads_sound ws R s : NReach ws R s -> NHeadsSound ws s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - rewrite Hi. intros j rl fs h Hj. destruct j; discriminate.
  - destruct (n_ord ws R s0 HR) as (Hp & Hr & Hd & Hs).
    destruct (n_stage ws R s0 HR) as (_ & _ & Bst & _).
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1];
      cbn [n_heads n_starts n_pos] in *; try exact IH.
    + (* NS_head: the new entry *)
      intros j rl0 fs0 h0 Hj. cbn [n_heads n_starts n_pos] in Hj |- *.
      destruct (Nat.lt_ge_cases j (length (n_heads s1))) as [Lt|Ge].
      * rewrite nth_error_app1 in Hj by exact Lt. exact (IH j rl0 fs0 h0 Hj).
      * rewrite nth_error_app2 in Hj by exact Ge.
        assert (Ej : j = length (n_heads s1)).
        { destruct (j - length (n_heads s1)) eqn:E; cbn in Hj;
            [lia|rewrite nth_error_nil in Hj; discriminate]. }
        rewrite Ej in *. rewrite Nat.sub_diag in Hj. cbn in Hj.
        injection Hj as <- <- <-.
        rewrite Eh, <- Bst, nth_middle.
        pose proof (head_end_sound (nbuf ws s1) rl fs h He) as HF.
        assert (HA : HeadAt (nbuf ws s1) rl h) by (exists fs; exact HF).
        pose proof (head_at_pos (nbuf ws s1) rl h HA) as Hpos.
        assert (E : skipn (n_pos s1) (xs ws) = nbuf ws s1 ++ skipn (n_read s1) (xs ws)).
        { unfold nbuf. rewrite <- (firstn_skipn (n_read s1) (xs ws)) at 1.
          rewrite skipn_app, length_firstn.
          replace (n_pos s1 - Init.Nat.min (n_read s1) (length (xs ws))) with 0 by lia.
          reflexivity. }
        replace (n_pos s1 + h - n_pos s1) with h by lia.
        split; [rewrite E; apply head_at_app; exact HA|lia].
    + (* NS_commit: the starts list only grows at the end *)
      intros j rl0 fs0 h0 Hj. cbn [n_heads n_starts n_pos] in Hj |- *.
      assert (Lj : j < length (n_heads s1))
        by (apply nth_error_Some; rewrite Hj; discriminate).
      assert (Lt : j < length (n_starts s1 ++ [n_pos s1])).
      { rewrite length_app, Bst. cbn [length]. lia. }
      rewrite !app_nth1 by exact Lt. exact (IH j rl0 fs0 h0 Hj).
Qed.

(** One association theorem for all three response events: the request it
    answers is the first one without a final response, its head has been
    parsed, and that head is a real head of the stream. *)
Theorem n_resp_head ws R s e s' i :
  NReach ws R s -> NStep ws R s e s' -> resp_target e = Some i ->
  i = n_fin s /\ 0 < n_read s /\
  exists rl fs h a, nth_error (n_heads s) i = Some (rl, fs, h) /\
                    HeadAt (skipn a (xs ws)) rl (h - a) /\ a < h.
Proof.
  intros HR Hst Hi.
  destruct (n_resp_first_unanswered ws R s e s' i Hst Hi) as (Ef & _ & Li).
  destruct (n_stage ws R s HR) as (_ & _ & _ & _ & _ & _ & Hrd).
  destruct (nth_error_heads s i Li) as (rl & fs & h & Hn).
  split; [exact Ef|]. split; [apply Hrd; lia|].
  exists rl, fs, h, (nth i (n_starts s ++ [n_pos s]) 0).
  split; [exact Hn|]. exact (n_heads_sound ws R s HR i rl fs h Hn).
Qed.
